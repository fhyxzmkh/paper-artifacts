from pathlib import Path
import urllib.request,os,hashlib
p=Path(os.environ['CIFAR_ROOT'])/'fashion'
p.mkdir(exist_ok=True)
for f,md in [('train-images-idx3-ubyte.gz','8d4fb7e6c68d591d4c3dfef9ec88bf0d'),('train-labels-idx1-ubyte.gz','25c81989df183df01b3e8a0aad5dffbe'),('t10k-images-idx3-ubyte.gz','bef4ecab320f06d8554ea6380940ec79'),('t10k-labels-idx1-ubyte.gz','bb300cfdad3c16e7a12a480ee83cd310')]:
 out=p/f
 if not out.is_file() or hashlib.md5(out.read_bytes()).hexdigest()!=md:
    for host in ['https://raw.githubusercontent.com/zalandoresearch/fashion-mnist/master/data/fashion/','https://storage.googleapis.com/tensorflow/tf-keras-datasets/']:
        try:
            buf=urllib.request.urlopen(host+f,timeout=60).read()
            if hashlib.md5(buf).hexdigest()==md:
                out.write_bytes(buf)
                break
        except Exception as e: print(str(e))
 assert hashlib.md5(out.read_bytes()).hexdigest()==md
 print(f,md,flush=True)
