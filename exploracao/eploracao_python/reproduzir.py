"""Immutable reference reproduction; new directory outside distribution only."""
from pathlib import Path
import subprocess,sys,json,argparse,platform,hashlib,tempfile,os
import numpy, scipy, cryptography
root=Path(__file__).resolve().parent.parent
runs=[('EMAR_SB_validacao.py','EMAR_SB_resultados.json'),('EMAR_SB_verificacao_lp.py','EMAR_SB_resultado_lp.json'),('EMAR_SB_adversarial.py','EMAR_SB_adversarial.json'),('EMAR_SB_certificacao.py','EMAR_SB_certificacao.json'),('EMAR_SB_novas_verificacoes.py','EMAR_SB_novas_verificacoes.json'),('EMAR_SB_auditoria.py','EMAR_SB_auditoria.json'),('test_v2.py','v2.json'),('test_v3.py','v3.json'),('test_v4.py','v4.json'),('test_v5.py','v5.json')]

def hashes():
    return {str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',type=Path);args=parser.parse_args()
    if args.out is None: out=Path(tempfile.mkdtemp(prefix='EMAR_SB_v5_reexecucao_'))
    else:
        out=args.out.resolve()
        if out==root or root in out.parents or out in root.parents: parser.error('output must be a new directory outside the package')
        try: out.mkdir(parents=True,exist_ok=False)
        except FileExistsError: parser.error('output directory already exists')
    before=hashes(); expected={name:json.loads((root/'resultados'/name).read_text(encoding='utf8')) for _,name in runs}
    report={'python':platform.python_version(),'numpy':numpy.__version__,'scipy':scipy.__version__,'cryptography':cryptography.__version__,'runs':[]}
    for script,baseline in runs:
        proc=subprocess.run([sys.executable,'-B',str(root/'codigo'/script)],cwd=out,capture_output=True,text=True,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
        (out/baseline).write_text(proc.stdout,encoding='utf8');(out/(script+'.log')).write_text(proc.stderr,encoding='utf8')
        try: equal=json.loads(proc.stdout)==expected[baseline]
        except ValueError: equal=False
        report['runs'].append({'script':script,'exit_code':proc.returncode,'json_equal':equal})
    report['package_unchanged']=before==hashes(); report['all_equal']=report['package_unchanged'] and all(r['exit_code']==0 and r['json_equal'] for r in report['runs'])
    report['output_dir']=str(out); (out/'report.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8');print(json.dumps(report,indent=2));return 0 if report['all_equal'] else 1
if __name__=='__main__': sys.exit(main())
