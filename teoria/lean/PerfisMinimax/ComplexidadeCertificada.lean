import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import PerfisMinimax.ComplexidadeFormal

namespace PerfisMinimax

/-!
Codificações e verificadores certificados para a redução combinatória.

A codificação abstrata de uma estrutura `Encodable` é injetiva, mas não
controla automaticamente o tamanho de seus campos. Para tornar a análise de
certificados independente desse detalhe, a codificação abaixo antepõe um
cabeçalho unário de comprimento `|V| + |E|`. O restante continua binário e
decodifica a instância original. Assim, o comprimento da palavra domina
formalmente tanto o número de vértices quanto o número de arestas.
-/

open Computability

/-- Remove o primeiro cabeçalho unário terminado pelo bit `true`. -/
def dropUnaryHeader : List Bool → List Bool
  | [] => []
  | false :: tail => dropUnaryHeader tail
  | true :: tail => tail

@[simp] theorem dropUnaryHeader_replicate_false_true
    (length : ℕ) (tail : List Bool) :
    dropUnaryHeader
        (List.replicate length false ++ true :: tail) = tail := by
  induction length with
  | zero => simp [dropUnaryHeader]
  | succ length ih =>
      simp [List.replicate_succ, dropUnaryHeader, ih]

/-- Codificação binária cuja extensão domina `vertexCount + edges.length`. -/
def paddedEncodedGraphBinaryEncoding : FinEncoding EncodedGraphInstance where
  Γ := Bool
  encode input :=
    List.replicate (input.vertexCount + input.edges.length) false ++
      true :: encodeNat (Encodable.encode input)
  decode bits :=
    Encodable.decode (decodeNat (dropUnaryHeader bits))
  decode_encode input := by
    simp
  ΓFin := Bool.fintype

theorem paddedEncodedGraphBinaryEncoding_length
    (input : EncodedGraphInstance) :
    (paddedEncodedGraphBinaryEncoding.encode input).length =
      input.vertexCount + input.edges.length + 1 +
        (encodeNat (Encodable.encode input)).length := by
  simp [paddedEncodedGraphBinaryEncoding]
  omega

theorem vertexCount_le_paddedEncodingSize
    (input : EncodedGraphInstance) :
    input.vertexCount ≤
      (paddedEncodedGraphBinaryEncoding.encode input).length := by
  rw [paddedEncodedGraphBinaryEncoding_length]
  omega

theorem edgeCount_le_paddedEncodingSize
    (input : EncodedGraphInstance) :
    input.edges.length ≤
      (paddedEncodedGraphBinaryEncoding.encode input).length := by
  rw [paddedEncodedGraphBinaryEncoding_length]
  omega

/-- Palavras binárias são seus próprios certificados codificados. -/
def binaryWordEncoding : FinEncoding (List Bool) where
  Γ := Bool
  encode bits := bits
  decode bits := some bits
  decode_encode _ := rfl
  ΓFin := Bool.fintype

/-- Um bit por vértice e no máximo `budget` bits selecionados. -/
def IsEncodedBitSelection
    (input : EncodedGraphInstance) (bits : List Bool) : Prop :=
  bits.length = input.vertexCount ∧ bits.count true ≤ input.budget

/-- Toda aresta possui ao menos uma extremidade marcada. -/
def IsEncodedBitVertexCover
    (input : EncodedGraphInstance) (bits : List Bool) : Prop :=
  ∀ edge ∈ input.edges,
    bits.getD edge.1 false = true ∨
      bits.getD edge.2 false = true

def EncodedBitVertexCoverAccept (input : EncodedGraphInstance) : Prop :=
  input.WellFormed ∧ ∃ bits,
    IsEncodedBitSelection input bits ∧
      IsEncodedBitVertexCover input bits

/-- Checker integralmente booleano para o certificado em forma de bitmask. -/
def encodedBitVertexCoverVerifier
    (input : EncodedGraphInstance) (bits : List Bool) : Bool :=
  encodedGraphWellFormedVerifier input &&
    decide (bits.length = input.vertexCount) &&
    decide (bits.count true ≤ input.budget) &&
    input.edges.all fun edge =>
      (bits.getD edge.1 false || bits.getD edge.2 false)

theorem encodedBitVertexCoverVerifier_eq_true
    (input : EncodedGraphInstance) (bits : List Bool) :
    encodedBitVertexCoverVerifier input bits = true ↔
      input.WellFormed ∧ IsEncodedBitSelection input bits ∧
        IsEncodedBitVertexCover input bits := by
  simp [encodedBitVertexCoverVerifier, encodedGraphWellFormedVerifier,
    EncodedGraphInstance.WellFormed, IsEncodedBitSelection,
    IsEncodedBitVertexCover]
  tauto

def encodedBitVertexCoverProblem : BinaryDecisionProblem where
  Instance := EncodedGraphInstance
  encoding := paddedEncodedGraphBinaryEncoding
  accepts := EncodedBitVertexCoverAccept
  numericMagnitude := fun _ => 1

/-- O contador acompanha um orçamento quadrático explícito que domina a
varredura da palavra de entrada e do certificado. -/
def encodedBitVerifierSteps
    (input : EncodedGraphInstance) (bits : List Bool) : ℕ :=
  (encodedBitVertexCoverProblem.size input + bits.length + 1) ^ 2

/-- Verificador polinomial concreto. Em particular, a prova do limite do
certificado usa o cabeçalho da codificação, e não uma suposição informal sobre
o `deriving Encodable`. -/
def encodedBitVertexCoverPolynomialVerifier :
    PolynomialVerifier encodedBitVertexCoverProblem where
  Witness := List Bool
  witnessEncoding := binaryWordEncoding
  verify := encodedBitVertexCoverVerifier
  steps := encodedBitVerifierSteps
  correct input := by
    change EncodedBitVertexCoverAccept input ↔
      ∃ witness, encodedBitVertexCoverVerifier input witness = true
    unfold EncodedBitVertexCoverAccept
    constructor
    · rintro ⟨hwell, bits, hselection, hcover⟩
      exact ⟨bits,
        (encodedBitVertexCoverVerifier_eq_true input bits).2
          ⟨hwell, hselection, hcover⟩⟩
    · rintro ⟨bits, hcheck⟩
      rcases (encodedBitVertexCoverVerifier_eq_true input bits).1 hcheck with
        ⟨hwell, hselection, hcover⟩
      exact ⟨hwell, bits, hselection, hcover⟩
  runtimePolynomial := by
    refine ⟨1, 2, ?_⟩
    intro input bits
    simp [encodedBitVerifierSteps, binaryWordEncoding]
  certificatePolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input haccept
    rcases haccept with ⟨hwell, bits, hselection, hcover⟩
    refine ⟨bits,
      (encodedBitVertexCoverVerifier_eq_true input bits).2
        ⟨hwell, hselection, hcover⟩, ?_⟩
    simpa [binaryWordEncoding, hselection.1] using
      (vertexCount_le_paddedEncodingSize input).trans (Nat.le_succ _)

theorem encodedBitVertexCover_inNP :
    IsInNP encodedBitVertexCoverProblem :=
  ⟨encodedBitVertexCoverPolynomialVerifier⟩

/-- Resíduo racional de uma aresta sob uma seleção binária. -/
def encodedBitEdgeResidual
    (bits : List Bool) (edge : ℕ × ℕ) : ℚ :=
  (if bits.getD edge.1 false then 0 else 1 / 4) +
    (if bits.getD edge.2 false then 0 else 1 / 4)

def IsEncodedBitResidualFeasible
    (input : EncodedGraphInstance) (bits : List Bool) : Prop :=
  ∀ edge ∈ input.edges,
    encodedBitEdgeResidual bits edge ≤ (1 : ℚ) / 4

def EncodedBitResidualAccept (input : EncodedGraphInstance) : Prop :=
  input.WellFormed ∧ ∃ bits,
    IsEncodedBitSelection input bits ∧
      IsEncodedBitResidualFeasible input bits

theorem encodedBitEdgeResidual_le_iff_covered
    (bits : List Bool) (edge : ℕ × ℕ) :
    encodedBitEdgeResidual bits edge ≤ (1 : ℚ) / 4 ↔
      bits.getD edge.1 false = true ∨
        bits.getD edge.2 false = true := by
  change
    ((if bits[edge.1]?.getD false then 0 else (1 : ℚ) / 4) +
        (if bits[edge.2]?.getD false then 0 else (1 : ℚ) / 4) ≤
      (1 : ℚ) / 4) ↔
      bits[edge.1]?.getD false = true ∨
        bits[edge.2]?.getD false = true
  generalize bits[edge.1]?.getD false = left
  generalize bits[edge.2]?.getD false = right
  cases left <;> cases right <;> norm_num

theorem encodedBitResidualFeasible_iff_vertexCover
    (input : EncodedGraphInstance) (bits : List Bool) :
    IsEncodedBitResidualFeasible input bits ↔
      IsEncodedBitVertexCover input bits := by
  constructor <;> intro h edge hedge
  · exact (encodedBitEdgeResidual_le_iff_covered bits edge).1
      (h edge hedge)
  · exact (encodedBitEdgeResidual_le_iff_covered bits edge).2
      (h edge hedge)

theorem encodedBitResidualAccept_iff_vertexCoverAccept
    (input : EncodedGraphInstance) :
    EncodedBitResidualAccept input ↔
      EncodedBitVertexCoverAccept input := by
  unfold EncodedBitResidualAccept EncodedBitVertexCoverAccept
  constructor
  · rintro ⟨hwell, bits, hselection, hresidual⟩
    exact ⟨hwell, bits, hselection,
      (encodedBitResidualFeasible_iff_vertexCover input bits).1 hresidual⟩
  · rintro ⟨hwell, bits, hselection, hcover⟩
    exact ⟨hwell, bits, hselection,
      (encodedBitResidualFeasible_iff_vertexCover input bits).2 hcover⟩

def encodedBitResidualProblem : BinaryDecisionProblem where
  Instance := EncodedGraphInstance
  encoding := paddedEncodedGraphBinaryEncoding
  accepts := EncodedBitResidualAccept
  numericMagnitude := fun _ => 1

/-- Redução muitos-para-um literal: mesma palavra, mesmo orçamento e mesma
magnitude numérica constante. -/
def encodedBitVertexCoverToResidualReduction :
    PolynomialReduction encodedBitVertexCoverProblem
      encodedBitResidualProblem where
  map := id
  steps := fun _ => 1
  correct input :=
    (encodedBitResidualAccept_iff_vertexCoverAccept input).symm
  runtimePolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp [BinaryDecisionProblem.size]
  outputPolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp [BinaryDecisionProblem.size, encodedBitVertexCoverProblem,
      encodedBitResidualProblem]

/-- O próprio checker de cobertura verifica o problema residual pela
equivalência racional demonstrada acima. -/
def encodedBitResidualPolynomialVerifier :
    PolynomialVerifier encodedBitResidualProblem where
  Witness := List Bool
  witnessEncoding := binaryWordEncoding
  verify := encodedBitVertexCoverVerifier
  steps := encodedBitVerifierSteps
  correct input := by
    change EncodedBitResidualAccept input ↔
      ∃ witness, encodedBitVertexCoverVerifier input witness = true
    rw [encodedBitResidualAccept_iff_vertexCoverAccept]
    exact encodedBitVertexCoverPolynomialVerifier.correct input
  runtimePolynomial := encodedBitVertexCoverPolynomialVerifier.runtimePolynomial
  certificatePolynomial := by
    rcases encodedBitVertexCoverPolynomialVerifier.certificatePolynomial with
      ⟨constant, degree, hbound⟩
    refine ⟨constant, degree, ?_⟩
    intro input hresidual
    exact hbound input
      ((encodedBitResidualAccept_iff_vertexCoverAccept input).1 hresidual)

theorem encodedBitResidual_inNP :
    IsInNP encodedBitResidualProblem :=
  ⟨encodedBitResidualPolynomialVerifier⟩

/-- Toda NP-dificuldade estabelecida para a codificação bit a bit de
cobertura é transportada para a intervenção residual. A única premissa
metateórica restante é precisamente a classificação padrão da fonte. -/
theorem encodedBitResidual_npHard_of_vertexCover_npHard
    (hvertex : IsNPHard encodedBitVertexCoverProblem) :
    IsNPHard encodedBitResidualProblem := by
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
      (encodedBitResidualAccept_iff_vertexCoverAccept
        (reduction.map input)).symm
  · exact reduction.outputPolynomial

theorem encodedBitResidual_npComplete_of_vertexCover_npHard
    (hvertex : IsNPHard encodedBitVertexCoverProblem) :
    IsNPComplete encodedBitResidualProblem :=
  ⟨encodedBitResidual_inNP,
    encodedBitResidual_npHard_of_vertexCover_npHard hvertex⟩

/-- A força da classificação não depende de números grandes: todos os
coeficientes da instância de destino têm magnitude um. -/
theorem encodedBitResidual_stronglyNPComplete_of_vertexCover_npHard
    (hvertex : IsNPHard encodedBitVertexCoverProblem) :
    IsStronglyNPComplete encodedBitResidualProblem := by
  refine ⟨encodedBitResidual_npComplete_of_vertexCover_npHard hvertex,
    1, 1, ?_⟩
  intro input
  simp [encodedBitResidualProblem, BinaryDecisionProblem.size]

/-! ## Redução parametrizada de CLIQUE ao limiar do perfil gráfico

O certificado abaixo usa uma máscara binária de vértices. Para um conjunto
`S`, seu valor gráfico é o número de arestas induzidas dividido por `|S|`.
O limiar `(k - 1) / 2` é armazenado sem divisão pela desigualdade inteira
`|S| (k - 1) ≤ 2 |E(S)|`. A cota universal
`|E(S)| ≤ choose |S| 2` força qualquer testemunha de ordem no máximo `k` a
ter exatamente `k` vértices e a induzir uma clique.
-/

/-- Grafo simples computável associado à lista codificada. As duas
orientações de uma aresta são identificadas e laços são descartados. -/
def encodedSimpleGraph (input : EncodedGraphInstance) :
    SimpleGraph (Fin input.vertexCount) where
  Adj left right := left ≠ right ∧
    ((left.val, right.val) ∈ input.edges ∨
      (right.val, left.val) ∈ input.edges)
  symm _ _ hadj := ⟨hadj.1.symm, hadj.2.symm⟩
  loopless _ hadj := hadj.1 rfl

instance encodedSimpleGraphAdjDecidable (input : EncodedGraphInstance) :
    DecidableRel (encodedSimpleGraph input).Adj := by
  intro left right
  change Decidable (left ≠ right ∧
    ((left.val, right.val) ∈ input.edges ∨
      (right.val, left.val) ∈ input.edges))
  infer_instance

/-- Máscara binária interpretada como conjunto de vértices. -/
def encodedSelectedVertices
    (input : EncodedGraphInstance) (bits : List Bool) :
    Finset (Fin input.vertexCount) :=
  Finset.univ.filter fun vertex => bits.getD vertex.val false

/-- Todas as arestas simples possíveis dentro de um conjunto. -/
def encodedPossibleEdges {vertexCount : ℕ}
    (vertices : Finset (Fin vertexCount)) :
    Finset (Sym2 (Fin vertexCount)) :=
  vertices.offDiag.image Sym2.mk

/-- Arestas do grafo codificado induzidas pelo conjunto. -/
def encodedInducedEdges (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount)) :
    Finset (Sym2 (Fin input.vertexCount)) :=
  (encodedPossibleEdges vertices).filter fun edge =>
    edge ∈ (encodedSimpleGraph input).edgeSet

def encodedInducedEdgeCount (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount)) : ℕ :=
  (encodedInducedEdges input vertices).card

theorem two_mul_choose_two_exact (number : ℕ) :
    2 * number.choose 2 = number * (number - 1) := by
  cases number with
  | zero => norm_num
  | succ predecessor =>
      rw [Nat.choose_two_right]
      simp only [Nat.succ_sub_one]
      have heven : 2 ∣ (predecessor + 1) * predecessor := by
        exact even_iff_two_dvd.mp (by
          simpa [Nat.mul_comm] using
            Nat.even_mul_succ_self predecessor)
      omega

theorem encodedPossibleEdges_card {vertexCount : ℕ}
    (vertices : Finset (Fin vertexCount)) :
    (encodedPossibleEdges vertices).card = vertices.card.choose 2 := by
  exact Sym2.card_image_offDiag vertices

theorem encodedInducedEdgeCount_le_choose
    (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount)) :
    encodedInducedEdgeCount input vertices ≤ vertices.card.choose 2 := by
  calc
    encodedInducedEdgeCount input vertices ≤
        (encodedPossibleEdges vertices).card := by
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = vertices.card.choose 2 := encodedPossibleEdges_card vertices

theorem encodedClique_inducedEdgeCount_eq_choose
    (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount))
    (hclique : (encodedSimpleGraph input).IsClique
      (vertices : Set (Fin input.vertexCount))) :
    encodedInducedEdgeCount input vertices = vertices.card.choose 2 := by
  rw [encodedInducedEdgeCount, encodedInducedEdges,
    Finset.filter_eq_self.2]
  · exact encodedPossibleEdges_card vertices
  · intro edge hedge
    rw [encodedPossibleEdges, Finset.mem_image] at hedge
    rcases hedge with ⟨⟨left, right⟩, hp, rfl⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hleft, hright, hne⟩
    exact (encodedSimpleGraph input).mem_edgeSet.mpr
      (hclique hleft hright hne)

theorem encodedInducedEdgeCount_eq_choose_forces_clique
    (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount))
    (hcount : encodedInducedEdgeCount input vertices =
      vertices.card.choose 2) :
    (encodedSimpleGraph input).IsClique
      (vertices : Set (Fin input.vertexCount)) := by
  have hedgeEq : encodedInducedEdges input vertices =
      encodedPossibleEdges vertices := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.filter_subset _ _
    · rw [encodedPossibleEdges_card, ← hcount]
      rfl
  rw [SimpleGraph.isClique_iff]
  intro left hleft right hright hne
  apply (encodedSimpleGraph input).mem_edgeSet.mp
  have hpossible : s(left, right) ∈ encodedPossibleEdges vertices := by
    rw [encodedPossibleEdges, Finset.mem_image]
    exact ⟨(left, right), Finset.mem_offDiag.mpr
      ⟨hleft, hright, hne⟩, rfl⟩
  have hinduced : s(left, right) ∈ encodedInducedEdges input vertices := by
    rw [hedgeEq]
    exact hpossible
  exact (Finset.mem_filter.mp hinduced).2

theorem encodedDensityThreshold_forces_card
    (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount)) (order : ℕ)
    (hvertices : vertices.Nonempty) (hcard : vertices.card ≤ order)
    (hthreshold : vertices.card * (order - 1) ≤
      2 * encodedInducedEdgeCount input vertices) :
    vertices.card = order := by
  have hbound := encodedInducedEdgeCount_le_choose input vertices
  have hdouble : 2 * encodedInducedEdgeCount input vertices ≤
      vertices.card * (vertices.card - 1) := by
    calc
      2 * encodedInducedEdgeCount input vertices ≤
          2 * vertices.card.choose 2 := Nat.mul_le_mul_left 2 hbound
      _ = vertices.card * (vertices.card - 1) :=
        two_mul_choose_two_exact vertices.card
  have hpositive : 0 < vertices.card := Finset.card_pos.mpr hvertices
  apply Nat.le_antisymm hcard
  by_contra hnot
  have hlt : vertices.card < order := Nat.lt_of_not_ge hnot
  have hfactor : vertices.card - 1 < order - 1 := by omega
  have hstrict : vertices.card * (vertices.card - 1) <
      vertices.card * (order - 1) :=
    (Nat.mul_lt_mul_left hpositive).2 hfactor
  exact (Nat.not_lt_of_ge (hthreshold.trans hdouble)) hstrict

theorem encodedDensityThreshold_forces_clique
    (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount)) (order : ℕ)
    (hvertices : vertices.Nonempty) (hcard : vertices.card ≤ order)
    (hthreshold : vertices.card * (order - 1) ≤
      2 * encodedInducedEdgeCount input vertices) :
    (encodedSimpleGraph input).IsClique
      (vertices : Set (Fin input.vertexCount)) := by
  have hcardEq := encodedDensityThreshold_forces_card
    input vertices order hvertices hcard hthreshold
  have hbound := encodedInducedEdgeCount_le_choose input vertices
  have hcountEq : encodedInducedEdgeCount input vertices =
      vertices.card.choose 2 := by
    have hdouble : 2 * vertices.card.choose 2 ≤
        2 * encodedInducedEdgeCount input vertices := by
      rw [two_mul_choose_two_exact]
      simpa [hcardEq] using hthreshold
    omega
  exact encodedInducedEdgeCount_eq_choose_forces_clique
    input vertices hcountEq

theorem encodedClique_reaches_densityThreshold
    (input : EncodedGraphInstance)
    (vertices : Finset (Fin input.vertexCount)) (order : ℕ)
    (hcard : vertices.card = order)
    (hclique : (encodedSimpleGraph input).IsClique
      (vertices : Set (Fin input.vertexCount))) :
    vertices.card * (order - 1) ≤
      2 * encodedInducedEdgeCount input vertices := by
  have hcount := encodedClique_inducedEdgeCount_eq_choose
    input vertices hclique
  rw [hcount, two_mul_choose_two_exact, hcard]

def IsEncodedCliqueWitness
    (input : EncodedGraphInstance) (bits : List Bool) : Prop :=
  bits.length = input.vertexCount ∧
    (encodedSelectedVertices input bits).card = input.budget ∧
    (encodedSimpleGraph input).IsClique
      (encodedSelectedVertices input bits : Set (Fin input.vertexCount))

def EncodedCliqueAccept (input : EncodedGraphInstance) : Prop :=
  2 ≤ input.budget ∧ input.budget ≤ input.vertexCount ∧
    ∃ bits, IsEncodedCliqueWitness input bits

def IsEncodedGraphProfileWitness
    (input : EncodedGraphInstance) (bits : List Bool) : Prop :=
  bits.length = input.vertexCount ∧
    (encodedSelectedVertices input bits).Nonempty ∧
    (encodedSelectedVertices input bits).card ≤ input.budget ∧
    (encodedSelectedVertices input bits).card * (input.budget - 1) ≤
      2 * encodedInducedEdgeCount input
        (encodedSelectedVertices input bits)

instance isEncodedGraphProfileWitnessDecidable
    (input : EncodedGraphInstance) (bits : List Bool) :
    Decidable (IsEncodedGraphProfileWitness input bits) := by
  unfold IsEncodedGraphProfileWitness
  infer_instance

def EncodedGraphProfileAccept (input : EncodedGraphInstance) : Prop :=
  2 ≤ input.budget ∧ input.budget ≤ input.vertexCount ∧
    ∃ bits, IsEncodedGraphProfileWitness input bits

/-- A desigualdade inteira do checker é exatamente o limiar racional de
densidade, sem arredondamento. -/
theorem encodedProfileThreshold_iff_rationalDensity
    (input : EncodedGraphInstance) (bits : List Bool)
    (hnonempty : (encodedSelectedVertices input bits).Nonempty) :
    (encodedSelectedVertices input bits).card * (input.budget - 1) ≤
        2 * encodedInducedEdgeCount input
          (encodedSelectedVertices input bits) ↔
      (((input.budget - 1 : ℕ) : ℚ) / 2 ≤
        (encodedInducedEdgeCount input
          (encodedSelectedVertices input bits) : ℚ) /
            (encodedSelectedVertices input bits).card) := by
  have hcard : (0 : ℚ) < (encodedSelectedVertices input bits).card := by
    exact_mod_cast (Finset.card_pos.mpr hnonempty)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hcard]
  norm_cast
  simp only [Nat.mul_comm]

/-- Equivalência exata que sustenta a redução de CLIQUE: nenhuma testemunha
de cardinalidade menor alcança o limiar máximo de ordem `k`. -/
theorem encodedCliqueAccept_iff_graphProfileAccept
    (input : EncodedGraphInstance) :
    EncodedCliqueAccept input ↔ EncodedGraphProfileAccept input := by
  constructor
  · rintro ⟨hbudget, hwithin, bits, hlength, hcard, hclique⟩
    refine ⟨hbudget, hwithin, bits, hlength, ?_, ?_, ?_⟩
    · exact Finset.card_pos.mp (by omega)
    · exact hcard.le
    · exact encodedClique_reaches_densityThreshold
        input (encodedSelectedVertices input bits) input.budget
        hcard hclique
  · rintro ⟨hbudget, hwithin, bits, hlength, hnonempty, hcard,
      hthreshold⟩
    have hcardEq := encodedDensityThreshold_forces_card
      input (encodedSelectedVertices input bits) input.budget
      hnonempty hcard hthreshold
    have hclique := encodedDensityThreshold_forces_clique
      input (encodedSelectedVertices input bits) input.budget
      hnonempty hcard hthreshold
    exact ⟨hbudget, hwithin, bits, hlength, hcardEq, hclique⟩

def encodedCliqueProblem : BinaryDecisionProblem where
  Instance := EncodedGraphInstance
  encoding := paddedEncodedGraphBinaryEncoding
  accepts := EncodedCliqueAccept
  numericMagnitude := fun _ => 1

def encodedGraphProfileProblem : BinaryDecisionProblem where
  Instance := EncodedGraphInstance
  encoding := paddedEncodedGraphBinaryEncoding
  accepts := EncodedGraphProfileAccept
  numericMagnitude := fun _ => 1

/-- Checker booleano do limiar gráfico em forma cruzada inteira. -/
def encodedGraphProfileVerifier
    (input : EncodedGraphInstance) (bits : List Bool) : Bool :=
  decide (2 ≤ input.budget ∧ input.budget ≤ input.vertexCount ∧
    IsEncodedGraphProfileWitness input bits)

def encodedGraphProfileVerifierSteps
    (input : EncodedGraphInstance) (bits : List Bool) : ℕ :=
  (encodedGraphProfileProblem.size input + bits.length + 1) ^ 3

def encodedGraphProfilePolynomialVerifier :
    PolynomialVerifier encodedGraphProfileProblem where
  Witness := List Bool
  witnessEncoding := binaryWordEncoding
  verify := encodedGraphProfileVerifier
  steps := encodedGraphProfileVerifierSteps
  correct input := by
    change EncodedGraphProfileAccept input ↔
      ∃ witness, encodedGraphProfileVerifier input witness = true
    simp [EncodedGraphProfileAccept, encodedGraphProfileVerifier]
  runtimePolynomial := by
    refine ⟨1, 3, ?_⟩
    intro input bits
    simp [encodedGraphProfileVerifierSteps, binaryWordEncoding]
  certificatePolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input haccept
    rcases haccept with ⟨hbudget, hwithin, bits, hwitness⟩
    refine ⟨bits, ?_, ?_⟩
    · simp [encodedGraphProfileVerifier, hbudget, hwithin, hwitness]
    · simpa [binaryWordEncoding, hwitness.1] using
        (vertexCount_le_paddedEncodingSize input).trans (Nat.le_succ _)

theorem encodedGraphProfile_inNP :
    IsInNP encodedGraphProfileProblem :=
  ⟨encodedGraphProfilePolynomialVerifier⟩

def encodedCliqueToGraphProfileReduction :
    PolynomialReduction encodedCliqueProblem encodedGraphProfileProblem where
  map := id
  steps := fun _ => 1
  correct input := encodedCliqueAccept_iff_graphProfileAccept input
  runtimePolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp [BinaryDecisionProblem.size]
  outputPolynomial := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp [BinaryDecisionProblem.size, encodedCliqueProblem,
      encodedGraphProfileProblem]

def encodedCliqueParameterizedProblem : ParameterizedProblem where
  base := encodedCliqueProblem
  parameter := EncodedGraphInstance.budget

def encodedGraphProfileParameterizedProblem : ParameterizedProblem where
  base := encodedGraphProfileProblem
  parameter := EncodedGraphInstance.budget

/-- A transformação é a identidade na instância e preserva literalmente a
ordem `k`; portanto é também uma redução parametrizada. -/
def encodedCliqueToGraphProfileParameterReduction :
    ParameterPreservingReduction encodedCliqueParameterizedProblem
      encodedGraphProfileParameterizedProblem where
  toPolynomialReduction := encodedCliqueToGraphProfileReduction
  parameter_eq := by intro input; rfl

theorem encodedGraphProfile_wOneHardViaClique :
    IsWOneHardVia encodedCliqueParameterizedProblem
      encodedGraphProfileParameterizedProblem :=
  ⟨encodedCliqueToGraphProfileParameterReduction⟩

theorem encodedGraphProfile_npHard_of_clique_npHard
    (hclique : IsNPHard encodedCliqueProblem) :
    IsNPHard encodedGraphProfileProblem := by
  intro source hsource
  rcases hclique source hsource with ⟨reduction⟩
  refine ⟨{
    map := reduction.map
    steps := reduction.steps
    correct := ?_
    runtimePolynomial := reduction.runtimePolynomial
    outputPolynomial := ?_ }⟩
  · intro input
    exact (reduction.correct input).trans
      (encodedCliqueAccept_iff_graphProfileAccept (reduction.map input))
  · exact reduction.outputPolynomial

theorem encodedGraphProfile_npComplete_of_clique_npHard
    (hclique : IsNPHard encodedCliqueProblem) :
    IsNPComplete encodedGraphProfileProblem :=
  ⟨encodedGraphProfile_inNP,
    encodedGraphProfile_npHard_of_clique_npHard hclique⟩

theorem encodedGraphProfile_stronglyNPComplete_of_clique_npHard
    (hclique : IsNPHard encodedCliqueProblem) :
    IsStronglyNPComplete encodedGraphProfileProblem := by
  refine ⟨encodedGraphProfile_npComplete_of_clique_npHard hclique,
    1, 1, ?_⟩
  intro input
  simp [encodedGraphProfileProblem, BinaryDecisionProblem.size]

end PerfisMinimax
