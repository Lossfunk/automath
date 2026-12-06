import time
import numpy as np
import onnxruntime as ort
from tokenizers import Tokenizer

prompts = [
    "The apprentice found the old map behind a shelf in the library, folded around a small brass compass. She brought both to the harbor just before the evening rain.",
    "A box contains eight blue balls and four green balls. We draw without replacement and record the number of green balls. How does the variance change when we double the number of draws?",
    "To make the unit test less brittle, separate the randomized inputs from the assertions. Start with the smallest case that distinguishes the two behaviors and write a deterministic test for it.",
    "At the next council meeting, residents will discuss changes to the bus timetable and how to keep access available to people who work late. The first proposal extends weekend service.",
    "In the upland watershed, snow melts sooner on slopes exposed to the afternoon sun. Measurements from several stations reveal distinct patterns in the timing of peak flow.",
    "A good chess puzzle begins with a position that looks balanced but contains a surprising resource. The obvious capture often fails because the king can retreat across the file.",
]
so = ort.SessionOptions()
so.intra_op_num_threads = 1
so.inter_op_num_threads = 1
so.log_severity_level = 3
session = ort.InferenceSession("model.onnx", sess_options=so,
                               providers=["CPUExecutionProvider"])
tok = Tokenizer.from_file("tokenizer.json")
past_names=[i.name for i in session.get_inputs() if i.name.startswith("past")]
rows=[]; ms=[]
for text in prompts:
    ids=tok.encode(text).ids
    past=[np.zeros((1,12,0,64),np.float32) for _ in past_names]
    for i,token in enumerate(ids):
        args = dict(zip(past_names,past))
        args["input_ids"]=np.array([[token]],np.int64)
        args["position_ids"]=np.array([[i]],np.int64)
        args["attention_mask"]=np.ones((1,i+1),np.int64)
        t=time.perf_counter()
        logits,*past=session.run(None,args)
        if i:ms.append((time.perf_counter()-t)*1e3)
        rows.append(logits.reshape(-1))
np.asarray(rows,dtype="<f4").tofile("logits.f32")
print("ONNX Runtime",ort.__version__, "cached single-token forward ms, median", np.median(ms),
      "rows",len(rows), "vocab",len(rows[0]))
