import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows00000_00032 : List CellEndpoint := [
  ⟨6810037,8000000⟩,
  ⟨6607716,6966365⟩,
  ⟨6486564,6768533⟩,
  ⟨6399274,6650191⟩,
  ⟨6330775,6564986⟩,
  ⟨6274276,6498159⟩,
  ⟨6226126,6443064⟩,
  ⟨6184127,6396129⟩,
  ⟨6146855,6355203⟩,
  ⟨6113330,6318894⟩,
  ⟨6082852,6286245⟩,
  ⟨6054899,6256570⟩,
  ⟨6029077,6229361⟩,
  ⟨6005075,6204231⟩,
  ⟨5982647,6180877⟩,
  ⟨5961595,6159060⟩,
  ⟨5941755,6138584⟩,
  ⟨5922991,6119290⟩,
  ⟨5905191,6101046⟩,
  ⟨5888256,6083741⟩,
  ⟨5872104,6067280⟩,
  ⟨5856665,6051583⟩,
  ⟨5841876,6036580⟩,
  ⟨5827683,6022211⟩,
  ⟨5814039,6008423⟩,
  ⟨5800901,5995170⟩,
  ⟨5788233,5982410⟩,
  ⟨5776000,5970108⟩,
  ⟨5764173,5958230⟩,
  ⟨5752726,5946747⟩,
  ⟨5741633,5935634⟩,
  ⟨5730873,5924866⟩
]

theorem screenA111900Block00000_00032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00000 screenA111900Boundary00032 screenA111900Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 0 screenA111900Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00032_00064 : List CellEndpoint := [
  ⟨5720426,5914423⟩,
  ⟨5710274,5904284⟩,
  ⟨5700399,5894432⟩,
  ⟨5690787,5884850⟩,
  ⟨5681424,5875525⟩,
  ⟨5672297,5866441⟩,
  ⟨5663393,5857587⟩,
  ⟨5654702,5848950⟩,
  ⟨5646213,5840521⟩,
  ⟨5637917,5832289⟩,
  ⟨5629806,5824244⟩,
  ⟨5621870,5816379⟩,
  ⟨5614102,5808684⟩,
  ⟨5606495,5801153⟩,
  ⟨5599042,5793779⟩,
  ⟨5591737,5786555⟩,
  ⟨5584574,5779474⟩,
  ⟨5577548,5772532⟩,
  ⟨5570652,5765722⟩,
  ⟨5563882,5759039⟩,
  ⟨5557234,5752480⟩,
  ⟨5550703,5746038⟩,
  ⟨5544284,5739710⟩,
  ⟨5537975,5733491⟩,
  ⟨5531770,5727379⟩,
  ⟨5525667,5721369⟩,
  ⟨5519662,5715457⟩,
  ⟨5513752,5709641⟩,
  ⟨5507934,5703917⟩,
  ⟨5502205,5698282⟩,
  ⟨5496562,5692734⟩,
  ⟨5491002,5687270⟩
]

theorem screenA111900Block00032_00064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00032 screenA111900Boundary00064 screenA111900Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 32 screenA111900Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00064_00096 : List CellEndpoint := [
  ⟨5485524,5681887⟩,
  ⟨5480124,5676582⟩,
  ⟨5474800,5671354⟩,
  ⟨5469551,5666201⟩,
  ⟨5464373,5661119⟩,
  ⟨5459265,5656107⟩,
  ⟨5454226,5651163⟩,
  ⟨5449253,5646285⟩,
  ⟨5444344,5641472⟩,
  ⟨5439498,5636721⟩,
  ⟨5434712,5632031⟩,
  ⟨5429987,5627401⟩,
  ⟨5425319,5622828⟩,
  ⟨5420708,5618311⟩,
  ⟨5416152,5613850⟩,
  ⟨5411650,5609442⟩,
  ⟨5407200,5605086⟩,
  ⟨5402801,5600781⟩,
  ⟨5398453,5596526⟩,
  ⟨5394153,5592320⟩,
  ⟨5389901,5588161⟩,
  ⟨5385695,5584048⟩,
  ⟨5381536,5579981⟩,
  ⟨5377420,5575958⟩,
  ⟨5373349,5571978⟩,
  ⟨5369320,5568041⟩,
  ⟨5365332,5564145⟩,
  ⟨5361386,5560289⟩,
  ⟨5357479,5556473⟩,
  ⟨5353612,5552696⟩,
  ⟨5349783,5548957⟩,
  ⟨5345992,5545255⟩
]

theorem screenA111900Block00064_00096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00064 screenA111900Boundary00096 screenA111900Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 64 screenA111900Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00096_00128 : List CellEndpoint := [
  ⟨5342237,5541590⟩,
  ⟨5338518,5537960⟩,
  ⟨5334835,5534365⟩,
  ⟨5331187,5530805⟩,
  ⟨5327572,5527278⟩,
  ⟨5323991,5523785⟩,
  ⟨5320442,5520324⟩,
  ⟨5316926,5516894⟩,
  ⟨5313441,5513496⟩,
  ⟨5309987,5510128⟩,
  ⟨5306563,5506790⟩,
  ⟨5303169,5503482⟩,
  ⟨5299805,5500202⟩,
  ⟨5296469,5496951⟩,
  ⟨5293161,5493728⟩,
  ⟨5289881,5490532⟩,
  ⟨5286629,5487364⟩,
  ⟨5283403,5484221⟩,
  ⟨5280204,5481105⟩,
  ⟨5277030,5478014⟩,
  ⟨5273882,5474949⟩,
  ⟨5270759,5471908⟩,
  ⟨5267661,5468891⟩,
  ⟨5264586,5465899⟩,
  ⟨5261536,5462930⟩,
  ⟨5258509,5459984⟩,
  ⟨5255506,5457060⟩,
  ⟨5252525,5454159⟩,
  ⟨5249566,5451281⟩,
  ⟨5246629,5448424⟩,
  ⟨5243715,5445588⟩,
  ⟨5240821,5442773⟩
]

theorem screenA111900Block00096_00128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00096 screenA111900Boundary00128 screenA111900Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 96 screenA111900Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00128_00160 : List CellEndpoint := [
  ⟨5237948,5439979⟩,
  ⟨5235097,5437206⟩,
  ⟨5232265,5434452⟩,
  ⟨5229454,5431719⟩,
  ⟨5226663,5429005⟩,
  ⟨5223891,5426310⟩,
  ⟨5221138,5423634⟩,
  ⟨5218404,5420976⟩,
  ⟨5215689,5418338⟩,
  ⟨5212993,5415717⟩,
  ⟨5210314,5413114⟩,
  ⟨5207654,5410529⟩,
  ⟨5205011,5407961⟩,
  ⟨5202386,5405410⟩,
  ⟨5199778,5402876⟩,
  ⟨5197186,5400359⟩,
  ⟨5194612,5397858⟩,
  ⟨5192054,5395374⟩,
  ⟨5189512,5392905⟩,
  ⟨5186987,5390453⟩,
  ⟨5184477,5388016⟩,
  ⟨5181983,5385594⟩,
  ⟨5179504,5383188⟩,
  ⟨5177041,5380796⟩,
  ⟨5174593,5378419⟩,
  ⟨5172159,5376057⟩,
  ⟨5169740,5373709⟩,
  ⟨5167336,5371376⟩,
  ⟨5164946,5369057⟩,
  ⟨5162571,5366751⟩,
  ⟨5160209,5364459⟩,
  ⟨5157861,5362181⟩
]

theorem screenA111900Block00128_00160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00128 screenA111900Boundary00160 screenA111900Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 128 screenA111900Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00160_00192 : List CellEndpoint := [
  ⟨5155527,5359916⟩,
  ⟨5153206,5357665⟩,
  ⟨5150898,5355426⟩,
  ⟨5148604,5353200⟩,
  ⟨5146322,5350987⟩,
  ⟨5144054,5348787⟩,
  ⟨5141798,5346599⟩,
  ⟨5139555,5344424⟩,
  ⟨5137324,5342260⟩,
  ⟨5135105,5340109⟩,
  ⟨5132899,5337969⟩,
  ⟨5130704,5335842⟩,
  ⟨5128522,5333725⟩,
  ⟨5126351,5331621⟩,
  ⟨5124191,5329527⟩,
  ⟨5122043,5327445⟩,
  ⟨5119907,5325374⟩,
  ⟨5117781,5323314⟩,
  ⟨5115667,5321265⟩,
  ⟨5113564,5319227⟩,
  ⟨5111471,5317199⟩,
  ⟨5109390,5315182⟩,
  ⟨5107319,5313175⟩,
  ⟨5105258,5311179⟩,
  ⟨5103208,5309192⟩,
  ⟨5101168,5307216⟩,
  ⟨5099138,5305250⟩,
  ⟨5097119,5303293⟩,
  ⟨5095109,5301347⟩,
  ⟨5093109,5299410⟩,
  ⟨5091119,5297482⟩,
  ⟨5089139,5295564⟩
]

theorem screenA111900Block00160_00192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00160 screenA111900Boundary00192 screenA111900Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 160 screenA111900Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00192_00224 : List CellEndpoint := [
  ⟨5087168,5293655⟩,
  ⟨5085207,5291756⟩,
  ⟨5083255,5289866⟩,
  ⟨5081312,5287985⟩,
  ⟨5079379,5286113⟩,
  ⟨5077454,5284250⟩,
  ⟨5075539,5282395⟩,
  ⟨5073633,5280550⟩,
  ⟨5071735,5278713⟩,
  ⟨5069846,5276884⟩,
  ⟨5067966,5275064⟩,
  ⟨5066095,5273253⟩,
  ⟨5064232,5271450⟩,
  ⟨5062377,5269655⟩,
  ⟨5060531,5267868⟩,
  ⟨5058693,5266089⟩,
  ⟨5056863,5264318⟩,
  ⟨5055042,5262556⟩,
  ⟨5053228,5260801⟩,
  ⟨5051422,5259054⟩,
  ⟨5049625,5257314⟩,
  ⟨5047835,5255583⟩,
  ⟨5046053,5253858⟩,
  ⟨5044278,5252142⟩,
  ⟨5042511,5250433⟩,
  ⟨5040752,5248731⟩,
  ⟨5039000,5247036⟩,
  ⟨5037256,5245349⟩,
  ⟨5035519,5243669⟩,
  ⟨5033789,5241996⟩,
  ⟨5032066,5240330⟩,
  ⟨5030351,5238671⟩
]

theorem screenA111900Block00192_00224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00192 screenA111900Boundary00224 screenA111900Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 192 screenA111900Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00224_00256 : List CellEndpoint := [
  ⟨5028643,5237019⟩,
  ⟨5026942,5235374⟩,
  ⟨5025247,5233736⟩,
  ⟨5023560,5232104⟩,
  ⟨5021880,5230479⟩,
  ⟨5020206,5228861⟩,
  ⟨5018539,5227250⟩,
  ⟨5016879,5225645⟩,
  ⟨5015225,5224046⟩,
  ⟨5013578,5222454⟩,
  ⟨5011937,5220868⟩,
  ⟨5010303,5219288⟩,
  ⟨5008676,5217715⟩,
  ⟨5007055,5216148⟩,
  ⟨5005440,5214587⟩,
  ⟨5003831,5213032⟩,
  ⟨5002228,5211484⟩,
  ⟨5000632,5209941⟩,
  ⟨4999042,5208404⟩,
  ⟨4997458,5206873⟩,
  ⟨4995880,5205348⟩,
  ⟨4994307,5203829⟩,
  ⟨4992741,5202316⟩,
  ⟨4991181,5200808⟩,
  ⟨4989626,5199306⟩,
  ⟨4988077,5197810⟩,
  ⟨4986534,5196319⟩,
  ⟨4984997,5194834⟩,
  ⟨4983465,5193355⟩,
  ⟨4981939,5191880⟩,
  ⟨4980419,5190412⟩,
  ⟨4978904,5188948⟩
]

theorem screenA111900Block00224_00256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00224 screenA111900Boundary00256 screenA111900Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 224 screenA111900Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00256_00288 : List CellEndpoint := [
  ⟨4977394,5187490⟩,
  ⟨4975890,5186038⟩,
  ⟨4974391,5184590⟩,
  ⟨4972898,5183148⟩,
  ⟨4971410,5181711⟩,
  ⟨4969927,5180279⟩,
  ⟨4968450,5178852⟩,
  ⟨4966977,5177430⟩,
  ⟨4965510,5176014⟩,
  ⟨4964048,5174602⟩,
  ⟨4962591,5173195⟩,
  ⟨4961139,5171793⟩,
  ⟨4959693,5170396⟩,
  ⟨4958251,5169004⟩,
  ⟨4956814,5167617⟩,
  ⟨4955382,5166235⟩,
  ⟨4953955,5164857⟩,
  ⟨4952532,5163484⟩,
  ⟨4951115,5162115⟩,
  ⟨4949702,5160752⟩,
  ⟨4948294,5159393⟩,
  ⟨4946891,5158038⟩,
  ⟨4945492,5156688⟩,
  ⟨4944098,5155343⟩,
  ⟨4942709,5154002⟩,
  ⟨4941324,5152665⟩,
  ⟨4939943,5151333⟩,
  ⟨4938568,5150006⟩,
  ⟨4937196,5148682⟩,
  ⟨4935829,5147363⟩,
  ⟨4934467,5146049⟩,
  ⟨4933109,5144738⟩
]

theorem screenA111900Block00256_00288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00256 screenA111900Boundary00288 screenA111900Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 256 screenA111900Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00288_00320 : List CellEndpoint := [
  ⟨4931755,5143432⟩,
  ⟨4930406,5142130⟩,
  ⟨4929061,5140832⟩,
  ⟨4927720,5139539⟩,
  ⟨4926384,5138249⟩,
  ⟨4925051,5136964⟩,
  ⟨4923723,5135683⟩,
  ⟨4922399,5134406⟩,
  ⟨4921079,5133132⟩,
  ⟨4919764,5131863⟩,
  ⟨4918452,5130598⟩,
  ⟨4917145,5129337⟩,
  ⟨4915841,5128079⟩,
  ⟨4914541,5126826⟩,
  ⟨4913246,5125576⟩,
  ⟨4911954,5124331⟩,
  ⟨4910667,5123089⟩,
  ⟨4909383,5121851⟩,
  ⟨4908103,5120616⟩,
  ⟨4906827,5119386⟩,
  ⟨4905555,5118159⟩,
  ⟨4904286,5116936⟩,
  ⟨4903022,5115716⟩,
  ⟨4901761,5114501⟩,
  ⟨4900504,5113288⟩,
  ⟨4899250,5112080⟩,
  ⟨4898000,5110875⟩,
  ⟨4896754,5109673⟩,
  ⟨4895512,5108476⟩,
  ⟨4894273,5107281⟩,
  ⟨4893038,5106090⟩,
  ⟨4891806,5104903⟩
]

theorem screenA111900Block00288_00320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00288 screenA111900Boundary00320 screenA111900Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 288 screenA111900Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00320_00352 : List CellEndpoint := [
  ⟨4890578,5103719⟩,
  ⟨4889354,5102539⟩,
  ⟨4888133,5101362⟩,
  ⟨4886915,5100188⟩,
  ⟨4885701,5099018⟩,
  ⟨4884490,5097851⟩,
  ⟨4883283,5096687⟩,
  ⟨4882079,5095527⟩,
  ⟨4880879,5094370⟩,
  ⟨4879682,5093216⟩,
  ⟨4878488,5092066⟩,
  ⟨4877298,5090919⟩,
  ⟨4876111,5089775⟩,
  ⟨4874927,5088634⟩,
  ⟨4873747,5087497⟩,
  ⟨4872570,5086362⟩,
  ⟨4871396,5085231⟩,
  ⟨4870225,5084103⟩,
  ⟨4869057,5082978⟩,
  ⟨4867893,5081856⟩,
  ⟨4866732,5080737⟩,
  ⟨4865574,5079621⟩,
  ⟨4864419,5078508⟩,
  ⟨4863267,5077399⟩,
  ⟨4862118,5076292⟩,
  ⟨4860972,5075188⟩,
  ⟨4859830,5074087⟩,
  ⟨4858690,5072989⟩,
  ⟨4857554,5071895⟩,
  ⟨4856420,5070803⟩,
  ⟨4855290,5069714⟩,
  ⟨4854162,5068627⟩
]

theorem screenA111900Block00320_00352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00320 screenA111900Boundary00352 screenA111900Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 320 screenA111900Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00352_00384 : List CellEndpoint := [
  ⟨4853037,5067544⟩,
  ⟨4851916,5066464⟩,
  ⟨4850797,5065386⟩,
  ⟨4849681,5064311⟩,
  ⟨4848568,5063239⟩,
  ⟨4847458,5062170⟩,
  ⟨4846351,5061104⟩,
  ⟨4845246,5060040⟩,
  ⟨4844145,5058979⟩,
  ⟨4843046,5057921⟩,
  ⟨4841950,5056866⟩,
  ⟨4840857,5055813⟩,
  ⟨4839767,5054763⟩,
  ⟨4838679,5053716⟩,
  ⟨4837594,5052671⟩,
  ⟨4836512,5051629⟩,
  ⟨4835433,5050590⟩,
  ⟨4834356,5049553⟩,
  ⟨4833282,5048519⟩,
  ⟨4832210,5047487⟩,
  ⟨4831142,5046458⟩,
  ⟨4830076,5045432⟩,
  ⟨4829012,5044408⟩,
  ⟨4827951,5043387⟩,
  ⟨4826893,5042368⟩,
  ⟨4825837,5041351⟩,
  ⟨4824784,5040338⟩,
  ⟨4823734,5039326⟩,
  ⟨4822686,5038318⟩,
  ⟨4821640,5037311⟩,
  ⟨4820598,5036307⟩,
  ⟨4819557,5035306⟩
]

theorem screenA111900Block00352_00384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00352 screenA111900Boundary00384 screenA111900Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 352 screenA111900Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00384_00416 : List CellEndpoint := [
  ⟨4818519,5034307⟩,
  ⟨4817484,5033310⟩,
  ⟨4816451,5032316⟩,
  ⟨4815420,5031324⟩,
  ⟨4814392,5030335⟩,
  ⟨4813367,5029348⟩,
  ⟨4812344,5028363⟩,
  ⟨4811323,5027381⟩,
  ⟨4810305,5026400⟩,
  ⟨4809289,5025423⟩,
  ⟨4808275,5024447⟩,
  ⟨4807264,5023474⟩,
  ⟨4806255,5022503⟩,
  ⟨4805248,5021535⟩,
  ⟨4804244,5020568⟩,
  ⟨4803242,5019604⟩,
  ⟨4802243,5018643⟩,
  ⟨4801245,5017683⟩,
  ⟨4800250,5016726⟩,
  ⟨4799258,5015770⟩,
  ⟨4798267,5014817⟩,
  ⟨4797279,5013867⟩,
  ⟨4796293,5012918⟩,
  ⟨4795309,5011972⟩,
  ⟨4794328,5011027⟩,
  ⟨4793349,5010085⟩,
  ⟨4792372,5009145⟩,
  ⟨4791397,5008207⟩,
  ⟨4790424,5007272⟩,
  ⟨4789453,5006338⟩,
  ⟨4788485,5005406⟩,
  ⟨4787519,5004477⟩
]

theorem screenA111900Block00384_00416 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00384 screenA111900Boundary00416 screenA111900Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 384 screenA111900Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00416_00448 : List CellEndpoint := [
  ⟨4786555,5003550⟩,
  ⟨4785593,5002624⟩,
  ⟨4784633,5001701⟩,
  ⟨4783675,5000780⟩,
  ⟨4782720,4999861⟩,
  ⟨4781766,4998944⟩,
  ⟨4780815,4998028⟩,
  ⟨4779865,4997115⟩,
  ⟨4778918,4996204⟩,
  ⟨4777973,4995295⟩,
  ⟨4777029,4994388⟩,
  ⟨4776088,4993483⟩,
  ⟨4775149,4992580⟩,
  ⟨4774212,4991678⟩,
  ⟨4773277,4990779⟩,
  ⟨4772343,4989882⟩,
  ⟨4771412,4988986⟩,
  ⟨4770483,4988093⟩,
  ⟨4769556,4987201⟩,
  ⟨4768631,4986311⟩,
  ⟨4767707,4985424⟩,
  ⟨4766786,4984538⟩,
  ⟨4765867,4983654⟩,
  ⟨4764949,4982772⟩,
  ⟨4764034,4981891⟩,
  ⟨4763120,4981013⟩,
  ⟨4762208,4980136⟩,
  ⟨4761298,4979261⟩,
  ⟨4760390,4978388⟩,
  ⟨4759484,4977517⟩,
  ⟨4758580,4976648⟩,
  ⟨4757678,4975781⟩
]

theorem screenA111900Block00416_00448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00416 screenA111900Boundary00448 screenA111900Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 416 screenA111900Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00448_00480 : List CellEndpoint := [
  ⟨4756777,4974915⟩,
  ⟨4755878,4974051⟩,
  ⟨4754982,4973189⟩,
  ⟨4754087,4972329⟩,
  ⟨4753194,4971470⟩,
  ⟨4752302,4970613⟩,
  ⟨4751413,4969758⟩,
  ⟨4750525,4968905⟩,
  ⟨4749639,4968053⟩,
  ⟨4748755,4967203⟩,
  ⟨4747872,4966355⟩,
  ⟨4746992,4965509⟩,
  ⟨4746113,4964664⟩,
  ⟨4745236,4963821⟩,
  ⟨4744360,4962980⟩,
  ⟨4743487,4962140⟩,
  ⟨4742615,4961302⟩,
  ⟨4741745,4960466⟩,
  ⟨4740876,4959631⟩,
  ⟨4740009,4958798⟩,
  ⟨4739144,4957967⟩,
  ⟨4738281,4957137⟩,
  ⟨4737419,4956309⟩,
  ⟨4736559,4955483⟩,
  ⟨4735701,4954658⟩,
  ⟨4734845,4953835⟩,
  ⟨4733990,4953014⟩,
  ⟨4733136,4952194⟩,
  ⟨4732285,4951375⟩,
  ⟨4731435,4950559⟩,
  ⟨4730586,4949743⟩,
  ⟨4729739,4948930⟩
]

theorem screenA111900Block00448_00480 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00448 screenA111900Boundary00480 screenA111900Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 448 screenA111900Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00480_00512 : List CellEndpoint := [
  ⟨4728894,4948118⟩,
  ⟨4728051,4947307⟩,
  ⟨4727209,4946499⟩,
  ⟨4726369,4945691⟩,
  ⟨4725530,4944885⟩,
  ⟨4724693,4944081⟩,
  ⟨4723857,4943279⟩,
  ⟨4723023,4942477⟩,
  ⟨4722191,4941678⟩,
  ⟨4721360,4940880⟩,
  ⟨4720531,4940083⟩,
  ⟨4719703,4939288⟩,
  ⟨4718877,4938494⟩,
  ⟨4718052,4937702⟩,
  ⟨4717229,4936911⟩,
  ⟨4716408,4936122⟩,
  ⟨4715588,4935335⟩,
  ⟨4714769,4934548⟩,
  ⟨4713952,4933764⟩,
  ⟨4713137,4932980⟩,
  ⟨4712323,4932199⟩,
  ⟨4711510,4931418⟩,
  ⟨4710699,4930639⟩,
  ⟨4709890,4929862⟩,
  ⟨4709082,4929086⟩,
  ⟨4708275,4928311⟩,
  ⟨4707470,4927538⟩,
  ⟨4706666,4926766⟩,
  ⟨4705864,4925996⟩,
  ⟨4705063,4925227⟩,
  ⟨4704264,4924459⟩,
  ⟨4703466,4923693⟩
]

theorem screenA111900Block00480_00512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00480 screenA111900Boundary00512 screenA111900Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 480 screenA111900Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00000_00064 : List CellEndpoint := screenA111900Rows00000_00032++screenA111900Rows00032_00064
theorem screenA111900Block00000_00064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00000 screenA111900Boundary00064 screenA111900Rows00000_00064 :=
  screenA111900Block00000_00032.append screenA111900Block00032_00064

def screenA111900Rows00064_00128 : List CellEndpoint := screenA111900Rows00064_00096++screenA111900Rows00096_00128
theorem screenA111900Block00064_00128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00064 screenA111900Boundary00128 screenA111900Rows00064_00128 :=
  screenA111900Block00064_00096.append screenA111900Block00096_00128

def screenA111900Rows00000_00128 : List CellEndpoint := screenA111900Rows00000_00064++screenA111900Rows00064_00128
theorem screenA111900Block00000_00128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00000 screenA111900Boundary00128 screenA111900Rows00000_00128 :=
  screenA111900Block00000_00064.append screenA111900Block00064_00128

def screenA111900Rows00128_00192 : List CellEndpoint := screenA111900Rows00128_00160++screenA111900Rows00160_00192
theorem screenA111900Block00128_00192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00128 screenA111900Boundary00192 screenA111900Rows00128_00192 :=
  screenA111900Block00128_00160.append screenA111900Block00160_00192

def screenA111900Rows00192_00256 : List CellEndpoint := screenA111900Rows00192_00224++screenA111900Rows00224_00256
theorem screenA111900Block00192_00256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00192 screenA111900Boundary00256 screenA111900Rows00192_00256 :=
  screenA111900Block00192_00224.append screenA111900Block00224_00256

def screenA111900Rows00128_00256 : List CellEndpoint := screenA111900Rows00128_00192++screenA111900Rows00192_00256
theorem screenA111900Block00128_00256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00128 screenA111900Boundary00256 screenA111900Rows00128_00256 :=
  screenA111900Block00128_00192.append screenA111900Block00192_00256

def screenA111900Rows00000_00256 : List CellEndpoint := screenA111900Rows00000_00128++screenA111900Rows00128_00256
theorem screenA111900Block00000_00256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00000 screenA111900Boundary00256 screenA111900Rows00000_00256 :=
  screenA111900Block00000_00128.append screenA111900Block00128_00256

def screenA111900Rows00256_00320 : List CellEndpoint := screenA111900Rows00256_00288++screenA111900Rows00288_00320
theorem screenA111900Block00256_00320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00256 screenA111900Boundary00320 screenA111900Rows00256_00320 :=
  screenA111900Block00256_00288.append screenA111900Block00288_00320

def screenA111900Rows00320_00384 : List CellEndpoint := screenA111900Rows00320_00352++screenA111900Rows00352_00384
theorem screenA111900Block00320_00384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00320 screenA111900Boundary00384 screenA111900Rows00320_00384 :=
  screenA111900Block00320_00352.append screenA111900Block00352_00384

def screenA111900Rows00256_00384 : List CellEndpoint := screenA111900Rows00256_00320++screenA111900Rows00320_00384
theorem screenA111900Block00256_00384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00256 screenA111900Boundary00384 screenA111900Rows00256_00384 :=
  screenA111900Block00256_00320.append screenA111900Block00320_00384

def screenA111900Rows00384_00448 : List CellEndpoint := screenA111900Rows00384_00416++screenA111900Rows00416_00448
theorem screenA111900Block00384_00448 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00384 screenA111900Boundary00448 screenA111900Rows00384_00448 :=
  screenA111900Block00384_00416.append screenA111900Block00416_00448

def screenA111900Rows00448_00512 : List CellEndpoint := screenA111900Rows00448_00480++screenA111900Rows00480_00512
theorem screenA111900Block00448_00512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00448 screenA111900Boundary00512 screenA111900Rows00448_00512 :=
  screenA111900Block00448_00480.append screenA111900Block00480_00512

def screenA111900Rows00384_00512 : List CellEndpoint := screenA111900Rows00384_00448++screenA111900Rows00448_00512
theorem screenA111900Block00384_00512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00384 screenA111900Boundary00512 screenA111900Rows00384_00512 :=
  screenA111900Block00384_00448.append screenA111900Block00448_00512

def screenA111900Rows00256_00512 : List CellEndpoint := screenA111900Rows00256_00384++screenA111900Rows00384_00512
theorem screenA111900Block00256_00512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00256 screenA111900Boundary00512 screenA111900Rows00256_00512 :=
  screenA111900Block00256_00384.append screenA111900Block00384_00512

def screenA111900Rows00000_00512 : List CellEndpoint := screenA111900Rows00000_00256++screenA111900Rows00256_00512
theorem screenA111900Block00000_00512 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00000 screenA111900Boundary00512 screenA111900Rows00000_00512 :=
  screenA111900Block00000_00256.append screenA111900Block00256_00512

end V8.RealModel.ScreenGrid
