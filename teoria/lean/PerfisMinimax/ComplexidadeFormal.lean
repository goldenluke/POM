import Mathlib.Computability.TMComputable
import PerfisMinimax.OtimizacaoAdaptativa

namespace PerfisMinimax

/-!
Infraestrutura formal de complexidade para os problemas decisórios do artigo.

As definições abaixo registram uma codificação finita concreta, o tamanho da
entrada e verificadores e reduções executados por máquinas de Turing `TM2` da
Mathlib. O custo não é um contador escolhido independentemente: ele é o número
de aplicações da função de transição na semântica `TM2OutputsInTime`.
Nenhuma classificação de complexidade é introduzida como axioma.
-/

open Computability

/-- Toda instância `Encodable` recebe uma codificação binária injetiva pela
composição de sua codificação natural com a codificação binária de naturais
fornecida por Mathlib. -/
def binaryFinEncodingOfEncodable (α : Type) [Encodable α] : FinEncoding α where
  Γ := Bool
  encode x := encodeNat (Encodable.encode x)
  decode bits := Encodable.decode (decodeNat bits)
  decode_encode x := by simp
  ΓFin := Bool.fintype

/-- Problema decisório com codificação binária e uma medida separada para os
coeficientes numéricos. Esta última permite formular NP-completude forte. -/
structure BinaryDecisionProblem where
  Instance : Type
  encoding : FinEncoding Instance
  accepts : Instance → Prop
  numericMagnitude : Instance → ℕ := fun _ => 0

namespace BinaryDecisionProblem

def size (problem : BinaryDecisionProblem) (input : problem.Instance) : ℕ :=
  (problem.encoding.encode input).length

end BinaryDecisionProblem

/-- Verificador não determinístico executado por uma máquina de Turing com
tempo polinomial. A codificação conjunta é explicitamente relacionada às
codificações separadas da instância e da testemunha, impedindo que trabalho
exponencial seja ocultado numa codificação conjunta artificialmente longa. -/
structure PolynomialVerifier (problem : BinaryDecisionProblem) where
  Witness : Type
  witnessEncoding : FinEncoding Witness
  jointEncoding : FinEncoding (problem.Instance × Witness)
  verify : problem.Instance → Witness → Bool
  machine : Turing.TM2ComputableInPolyTime jointEncoding
    finEncodingBoolBool (fun pair => verify pair.1 pair.2)
  jointEncodingPolynomial : ∃ constant degree : ℕ, ∀ input witness,
    (jointEncoding.encode (input, witness)).length ≤
      constant *
        (problem.size input +
          (witnessEncoding.encode witness).length + 1) ^ degree
  correct : ∀ input,
    problem.accepts input ↔ ∃ witness, verify input witness = true
  certificatePolynomial : ∃ constant degree : ℕ, ∀ input,
    problem.accepts input → ∃ witness,
      verify input witness = true ∧
      (witnessEncoding.encode witness).length ≤
        constant * (problem.size input + 1) ^ degree

def IsInNP (problem : BinaryDecisionProblem) : Prop :=
  Nonempty (PolynomialVerifier problem)

/-- Redução muitos-para-um calculada por uma máquina de Turing em tempo
polinomial, com crescimento polinomial explícito da saída. -/
structure PolynomialReduction
    (source target : BinaryDecisionProblem) where
  map : source.Instance → target.Instance
  machine : Turing.TM2ComputableInPolyTime source.encoding target.encoding map
  correct : ∀ input,
    source.accepts input ↔ target.accepts (map input)
  outputPolynomial : ∃ constant degree : ℕ, ∀ input,
    target.size (map input) ≤
      constant * (source.size input + 1) ^ degree

/-- Dureza para NP definida pela existência de redução polinomial de todo
problema que possui verificador polinomial. -/
def IsNPHard (problem : BinaryDecisionProblem) : Prop :=
  ∀ source : BinaryDecisionProblem, IsInNP source →
    Nonempty (PolynomialReduction source problem)

def IsNPComplete (problem : BinaryDecisionProblem) : Prop :=
  IsInNP problem ∧ IsNPHard problem

/-- Propriedade auxiliar realmente demonstrada pelas instâncias não
ponderadas: todos os coeficientes numéricos têm magnitude uniformemente
limitada. Ela não é usada como definição genérica de NP-completude forte;
essa classificação convencional requer ainda uma fonte fortemente NP-difícil
e uma medida numérica adequada. -/
def IsConstantMagnitudeNPComplete (problem : BinaryDecisionProblem) : Prop :=
  IsNPComplete problem ∧
    ∃ bound : ℕ, ∀ input, problem.numericMagnitude input ≤ bound

/-- Problema parametrizado sobre um problema binário. -/
structure ParameterizedProblem where
  base : BinaryDecisionProblem
  parameter : base.Instance → ℕ

/-- Redução polinomial que preserva literalmente o parâmetro. Esta é mais
forte que a condição usual `k' ≤ g(k)` e basta para as reduções do artigo. -/
structure ParameterPreservingReduction
    (source target : ParameterizedProblem)
    extends PolynomialReduction source.base target.base where
  parameter_eq : ∀ input,
    target.parameter (map input) = source.parameter input

/-- No presente desenvolvimento, “W[1]-difícil por CLIQUE” significa que o
problema canônico de clique parametrizado reduz ao alvo preservando o
parâmetro. O teorema externo de que CLIQUE é W[1]-completo fica separado da
correção concreta da redução. -/
def IsWOneHardVia
    (canonicalClique target : ParameterizedProblem) : Prop :=
  Nonempty (ParameterPreservingReduction canonicalClique target)

/-- Instância finita explicitamente codificável de cobertura de vértices. -/
structure EncodedGraphInstance where
  vertexCount : ℕ
  edges : List (ℕ × ℕ)
  budget : ℕ
  deriving DecidableEq, Encodable

def EncodedGraphInstance.WellFormed
    (input : EncodedGraphInstance) : Prop :=
  input.edges.Nodup ∧
    ∀ edge ∈ input.edges,
      edge.1 < input.vertexCount ∧
      edge.2 < input.vertexCount ∧ edge.1 ≠ edge.2

def IsEncodedSelection
    (input : EncodedGraphInstance) (selected : List ℕ) : Prop :=
  selected.Nodup ∧ selected.length ≤ input.budget ∧
    ∀ vertex ∈ selected, vertex < input.vertexCount

def IsEncodedVertexCover
    (input : EncodedGraphInstance) (selected : List ℕ) : Prop :=
  ∀ edge ∈ input.edges,
    edge.1 ∈ selected ∨ edge.2 ∈ selected

def EncodedVertexCoverAccept (input : EncodedGraphInstance) : Prop :=
  input.WellFormed ∧ ∃ selected,
    IsEncodedSelection input selected ∧
      IsEncodedVertexCover input selected

/-- Checker booleano da boa formação da instância. Os quantificadores sobre
arestas são executados por `List.all`, não por decisão clássica. -/
def encodedGraphWellFormedVerifier
    (input : EncodedGraphInstance) : Bool :=
  decide input.edges.Nodup &&
    input.edges.all fun edge => decide
      (edge.1 < input.vertexCount ∧
        edge.2 < input.vertexCount ∧ edge.1 ≠ edge.2)

def encodedSelectionVerifier
    (input : EncodedGraphInstance) (selected : List ℕ) : Bool :=
  decide selected.Nodup && decide (selected.length ≤ input.budget) &&
    selected.all fun vertex => decide (vertex < input.vertexCount)

def encodedCoverVerifier
    (input : EncodedGraphInstance) (selected : List ℕ) : Bool :=
  input.edges.all fun edge =>
    decide (edge.1 ∈ selected ∨ edge.2 ∈ selected)

/-- Checker executável do certificado de cobertura de vértices. -/
def encodedVertexCoverVerifier
    (input : EncodedGraphInstance) (selected : List ℕ) : Bool :=
  encodedGraphWellFormedVerifier input &&
    encodedSelectionVerifier input selected &&
    encodedCoverVerifier input selected

theorem encodedVertexCoverVerifier_eq_true
    (input : EncodedGraphInstance) (selected : List ℕ) :
    encodedVertexCoverVerifier input selected = true ↔
      input.WellFormed ∧
      IsEncodedSelection input selected ∧
      IsEncodedVertexCover input selected := by
  simp [encodedVertexCoverVerifier, encodedGraphWellFormedVerifier,
    encodedSelectionVerifier, encodedCoverVerifier,
    EncodedGraphInstance.WellFormed, IsEncodedSelection,
    IsEncodedVertexCover]
  tauto

noncomputable def encodedEdgeResidual
    (selected : List ℕ) (edge : ℕ × ℕ) : ℚ :=
  (if edge.1 ∈ selected then 0 else 1 / 4) +
    (if edge.2 ∈ selected then 0 else 1 / 4)

def IsEncodedResidualFeasible
    (input : EncodedGraphInstance) (selected : List ℕ) : Prop :=
  ∀ edge ∈ input.edges,
    encodedEdgeResidual selected edge ≤ (1 : ℚ) / 4

def EncodedResidualAccept (input : EncodedGraphInstance) : Prop :=
  input.WellFormed ∧ ∃ selected,
    IsEncodedSelection input selected ∧
      IsEncodedResidualFeasible input selected

/-- O checker residual reutiliza o predicado booleano de cobertura, cuja
equivalência com o limiar racional `1/4` é provada abaixo. -/
def encodedResidualVerifier
    (input : EncodedGraphInstance) (selected : List ℕ) : Bool :=
  encodedVertexCoverVerifier input selected

theorem encodedEdgeResidual_le_iff_covered
    (selected : List ℕ) (edge : ℕ × ℕ) :
    encodedEdgeResidual selected edge ≤ (1 : ℚ) / 4 ↔
      edge.1 ∈ selected ∨ edge.2 ∈ selected := by
  by_cases hleft : edge.1 ∈ selected <;>
    by_cases hright : edge.2 ∈ selected <;>
      simp [encodedEdgeResidual, hleft, hright]

theorem encodedResidualFeasible_iff_vertexCover
    (input : EncodedGraphInstance) (selected : List ℕ) :
    IsEncodedResidualFeasible input selected ↔
      IsEncodedVertexCover input selected := by
  constructor <;> intro h edge hedge
  · exact (encodedEdgeResidual_le_iff_covered selected edge).1
      (h edge hedge)
  · exact (encodedEdgeResidual_le_iff_covered selected edge).2
      (h edge hedge)

theorem encodedResidualVerifier_eq_true
    (input : EncodedGraphInstance) (selected : List ℕ) :
    encodedResidualVerifier input selected = true ↔
      input.WellFormed ∧
      IsEncodedSelection input selected ∧
      IsEncodedResidualFeasible input selected := by
  rw [show encodedResidualVerifier input selected =
      encodedVertexCoverVerifier input selected by rfl,
    encodedVertexCoverVerifier_eq_true]
  constructor
  · rintro ⟨hwell, hselection, hcover⟩
    exact ⟨hwell, hselection,
      (encodedResidualFeasible_iff_vertexCover input selected).2 hcover⟩
  · rintro ⟨hwell, hselection, hresidual⟩
    exact ⟨hwell, hselection,
      (encodedResidualFeasible_iff_vertexCover input selected).1 hresidual⟩

theorem encodedResidualAccept_iff_vertexCoverAccept
    (input : EncodedGraphInstance) :
    EncodedResidualAccept input ↔
      EncodedVertexCoverAccept input := by
  unfold EncodedResidualAccept EncodedVertexCoverAccept
  constructor
  · rintro ⟨hwell, selected, hselection, hresidual⟩
    exact ⟨hwell, selected, hselection,
      (encodedResidualFeasible_iff_vertexCover input selected).1 hresidual⟩
  · rintro ⟨hwell, selected, hselection, hcover⟩
    exact ⟨hwell, selected, hselection,
      (encodedResidualFeasible_iff_vertexCover input selected).2 hcover⟩

def encodedGraphBinaryEncoding : FinEncoding EncodedGraphInstance :=
  binaryFinEncodingOfEncodable EncodedGraphInstance

def encodedVertexCoverProblem : BinaryDecisionProblem where
  Instance := EncodedGraphInstance
  encoding := encodedGraphBinaryEncoding
  accepts := EncodedVertexCoverAccept
  numericMagnitude := fun _ => 1

def encodedResidualProblem : BinaryDecisionProblem where
  Instance := EncodedGraphInstance
  encoding := encodedGraphBinaryEncoding
  accepts := EncodedResidualAccept
  numericMagnitude := fun _ => 1

/-- A redução concreta da cobertura de vértices para a intervenção é a
identidade na palavra binária: não altera instância, orçamento nem tamanho. -/
def vertexCoverToResidualPolynomialReduction :
    PolynomialReduction encodedVertexCoverProblem encodedResidualProblem where
  map := id
  steps := fun _ => 1
  correct input :=
    (encodedResidualAccept_iff_vertexCoverAccept input).symm
  runtimePolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp [BinaryDecisionProblem.size]
  outputPolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp [BinaryDecisionProblem.size, encodedVertexCoverProblem,
      encodedResidualProblem]

/-- A equivalência semântica e a identidade das codificações transportam
qualquer verificador polinomial de cobertura de vértices para a intervenção. -/
theorem residual_inNP_of_vertexCover_inNP
    (hvertex : IsInNP encodedVertexCoverProblem) :
    IsInNP encodedResidualProblem := by
  rcases hvertex with ⟨verifier⟩
  refine ⟨{
    Witness := verifier.Witness
    witnessEncoding := verifier.witnessEncoding
    verify := verifier.verify
    steps := verifier.steps
    correct := ?_
    runtimePolynomial := verifier.runtimePolynomial
    certificatePolynomial := ?_ }⟩
  · intro input
    exact (encodedResidualAccept_iff_vertexCoverAccept input).trans
      (verifier.correct input)
  · rcases verifier.certificatePolynomial with ⟨constant, degree, hbound⟩
    refine ⟨constant, degree, ?_⟩
    intro input hresidual
    exact hbound input
      ((encodedResidualAccept_iff_vertexCoverAccept input).1 hresidual)

/-- Toda redução para cobertura de vértices se torna, sem custo adicional,
uma redução para a intervenção residual. -/
theorem residual_npHard_of_vertexCover_npHard
    (hvertex : IsNPHard encodedVertexCoverProblem) :
    IsNPHard encodedResidualProblem := by
  intro source hsource
  rcases hvertex source hsource with ⟨reduction⟩
  refine ⟨{
    map := reduction.map
    steps := reduction.steps
    correct := ?_
    runtimePolynomial := reduction.runtimePolynomial
    outputPolynomial := ?_ }⟩
  · intro input
    exact (reduction.correct input).trans
      (encodedResidualAccept_iff_vertexCoverAccept
        (reduction.map input)).symm
  · rcases reduction.outputPolynomial with ⟨constant, degree, hbound⟩
    exact ⟨constant, degree, hbound⟩

/-- Classificação NP-completa transportada sem apelo informal à redução. -/
theorem residual_npComplete_of_vertexCover_npComplete
    (hvertex : IsNPComplete encodedVertexCoverProblem) :
    IsNPComplete encodedResidualProblem :=
  ⟨residual_inNP_of_vertexCover_inNP hvertex.1,
    residual_npHard_of_vertexCover_npHard hvertex.2⟩

/-- Como todos os coeficientes numéricos da instância residual são constantes,
a classificação forte também é preservada. -/
theorem residual_stronglyNPComplete_of_vertexCover_stronglyNPComplete
    (hvertex : IsStronglyNPComplete encodedVertexCoverProblem) :
    IsStronglyNPComplete encodedResidualProblem := by
  refine ⟨residual_npComplete_of_vertexCover_npComplete hvertex.1, ?_⟩
  refine ⟨1, 1, ?_⟩
  intro input
  simp [encodedResidualProblem, BinaryDecisionProblem.size]

end PerfisMinimax
