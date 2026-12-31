import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows00000_00032 : List CellEndpoint := [
  ⟨7049802,8000000⟩,
  ⟨6854287,7201114⟩,
  ⟨6737392,7009665⟩,
  ⟨6653258,6895303⟩,
  ⟨6587289,6813042⟩,
  ⟨6532914,6748573⟩,
  ⟨6486601,6695455⟩,
  ⟨6446225,6650227⟩,
  ⟨6410409,6610809⟩,
  ⟨6378208,6575852⟩,
  ⟨6348944,6544430⟩,
  ⟨6322114,6515881⟩,
  ⟨6297338,6489712⟩,
  ⟨6274315,6465550⟩,
  ⟨6252808,6443102⟩,
  ⟨6232626,6422135⟩,
  ⟨6213611,6402463⟩,
  ⟨6195631,6383932⟩,
  ⟨6178579,6366412⟩,
  ⟨6162360,6349798⟩,
  ⟨6146894,6333997⟩,
  ⟨6132113,6318932⟩,
  ⟨6117958,6304537⟩,
  ⟨6104376,6290752⟩,
  ⟨6091321,6277526⟩,
  ⟨6078753,6264816⟩,
  ⟨6066637,6252581⟩,
  ⟨6054939,6240786⟩,
  ⟨6043631,6229400⟩,
  ⟨6032688,6218395⟩,
  ⟨6022085,6207745⟩,
  ⟨6011802,6197428⟩
]

theorem screenB552400Block00000_00032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary00032 screenB552400Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 0 screenB552400Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00032_00064 : List CellEndpoint := [
  ⟨6001820,6187422⟩,
  ⟨5992120,6177710⟩,
  ⟨5982687,6168274⟩,
  ⟨5973507,6159099⟩,
  ⟨5964565,6150169⟩,
  ⟨5955849,6141472⟩,
  ⟨5947348,6132996⟩,
  ⟨5939052,6124729⟩,
  ⟨5930949,6116661⟩,
  ⟨5923032,6108783⟩,
  ⟨5915291,6101085⟩,
  ⟨5907719,6093560⟩,
  ⟨5900308,6086199⟩,
  ⟨5893051,6078995⟩,
  ⟨5885943,6071941⟩,
  ⟨5878976,6065032⟩,
  ⟨5872145,6058261⟩,
  ⟨5865445,6051623⟩,
  ⟨5858870,6045112⟩,
  ⟨5852417,6038723⟩,
  ⟨5846079,6032452⟩,
  ⟨5839854,6026295⟩,
  ⟨5833737,6020247⟩,
  ⟨5827724,6014304⟩,
  ⟨5821812,6008463⟩,
  ⟨5815997,6002720⟩,
  ⟨5810276,5997072⟩,
  ⟨5804646,5991516⟩,
  ⟨5799105,5986048⟩,
  ⟨5793648,5980666⟩,
  ⟨5788274,5975366⟩,
  ⟨5782980,5970148⟩
]

theorem screenB552400Block00032_00064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00032 screenB552400Boundary00064 screenB552400Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 32 screenB552400Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00064_00096 : List CellEndpoint := [
  ⟨5777763,5965007⟩,
  ⟨5772622,5959942⟩,
  ⟨5767554,5954950⟩,
  ⟨5762557,5950029⟩,
  ⟨5757629,5945178⟩,
  ⟨5752767,5940393⟩,
  ⟨5747971,5935674⟩,
  ⟨5743238,5931018⟩,
  ⟨5738567,5926424⟩,
  ⟨5733956,5921890⟩,
  ⟨5729404,5917415⟩,
  ⟨5724908,5912996⟩,
  ⟨5720468,5908633⟩,
  ⟨5716082,5904324⟩,
  ⟨5711748,5900068⟩,
  ⟨5707467,5895863⟩,
  ⟨5703235,5891708⟩,
  ⟨5699052,5887602⟩,
  ⟨5694917,5883543⟩,
  ⟨5690829,5879532⟩,
  ⟨5686787,5875565⟩,
  ⟨5682789,5871644⟩,
  ⟨5678835,5867765⟩,
  ⟨5674923,5863929⟩,
  ⟨5671053,5860135⟩,
  ⟨5667224,5856381⟩,
  ⟨5663435,5852667⟩,
  ⟨5659685,5848991⟩,
  ⟨5655973,5845354⟩,
  ⟨5652298,5841754⟩,
  ⟨5648661,5838190⟩,
  ⟨5645059,5834662⟩
]

theorem screenB552400Block00064_00096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00064 screenB552400Boundary00096 screenB552400Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 64 screenB552400Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00096_00128 : List CellEndpoint := [
  ⟨5641492,5831169⟩,
  ⟨5637960,5827710⟩,
  ⟨5634461,5824285⟩,
  ⟨5630996,5820893⟩,
  ⟨5627563,5817533⟩,
  ⟨5624162,5814204⟩,
  ⟨5620792,5810907⟩,
  ⟨5617453,5807640⟩,
  ⟨5614144,5804402⟩,
  ⟨5610865,5801195⟩,
  ⟨5607615,5798015⟩,
  ⟨5604393,5794864⟩,
  ⟨5601199,5791741⟩,
  ⟨5598033,5788645⟩,
  ⟨5594893,5785576⟩,
  ⟨5591780,5782533⟩,
  ⟨5588693,5779516⟩,
  ⟨5585632,5776524⟩,
  ⟨5582596,5773557⟩,
  ⟨5579584,5770614⟩,
  ⟨5576597,5767696⟩,
  ⟨5573634,5764801⟩,
  ⟨5570695,5761929⟩,
  ⟨5567778,5759081⟩,
  ⟨5564885,5756255⟩,
  ⟨5562014,5753451⟩,
  ⟨5559164,5750669⟩,
  ⟨5556337,5747908⟩,
  ⟨5553531,5745169⟩,
  ⟨5550746,5742450⟩,
  ⟨5547981,5739751⟩,
  ⟨5545238,5737073⟩
]

theorem screenB552400Block00096_00128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00096 screenB552400Boundary00128 screenB552400Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 96 screenB552400Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00128_00160 : List CellEndpoint := [
  ⟨5542514,5734415⟩,
  ⟨5539810,5731776⟩,
  ⟨5537125,5729157⟩,
  ⟨5534460,5726556⟩,
  ⟨5531813,5723974⟩,
  ⟨5529185,5721410⟩,
  ⟨5526576,5718865⟩,
  ⟨5523985,5716338⟩,
  ⟨5521411,5713828⟩,
  ⟨5518855,5711335⟩,
  ⟨5516317,5708859⟩,
  ⟨5513795,5706401⟩,
  ⟨5511291,5703959⟩,
  ⟨5508803,5701533⟩,
  ⟨5506331,5699124⟩,
  ⟨5503876,5696730⟩,
  ⟨5501437,5694353⟩,
  ⟨5499013,5691991⟩,
  ⟨5496605,5689644⟩,
  ⟨5494212,5687312⟩,
  ⟨5491835,5684995⟩,
  ⟨5489472,5682693⟩,
  ⟨5487124,5680405⟩,
  ⟨5484791,5678132⟩,
  ⟨5482472,5675873⟩,
  ⟨5480167,5673628⟩,
  ⟨5477876,5671397⟩,
  ⟨5475600,5669179⟩,
  ⟨5473336,5666975⟩,
  ⟨5471087,5664784⟩,
  ⟨5468850,5662606⟩,
  ⟨5466627,5660441⟩
]

theorem screenB552400Block00128_00160 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00128 screenB552400Boundary00160 screenB552400Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 128 screenB552400Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00160_00192 : List CellEndpoint := [
  ⟨5464417,5658289⟩,
  ⟨5462219,5656149⟩,
  ⟨5460035,5654022⟩,
  ⟨5457862,5651907⟩,
  ⟨5455703,5649805⟩,
  ⟨5453555,5647715⟩,
  ⟨5451420,5645636⟩,
  ⟨5449296,5643569⟩,
  ⟨5447185,5641514⟩,
  ⟨5445085,5639471⟩,
  ⟨5442997,5637438⟩,
  ⟨5440920,5635417⟩,
  ⟨5438854,5633407⟩,
  ⟨5436800,5631408⟩,
  ⟨5434756,5629420⟩,
  ⟨5432724,5627443⟩,
  ⟨5430702,5625476⟩,
  ⟨5428691,5623520⟩,
  ⟨5426691,5621574⟩,
  ⟨5424701,5619639⟩,
  ⟨5422721,5617713⟩,
  ⟨5420752,5615798⟩,
  ⟨5418793,5613892⟩,
  ⟨5416843,5611997⟩,
  ⟨5414904,5610111⟩,
  ⟨5412975,5608235⟩,
  ⟨5411055,5606368⟩,
  ⟨5409145,5604511⟩,
  ⟨5407244,5602663⟩,
  ⟨5405353,5600824⟩,
  ⟨5403471,5598994⟩,
  ⟨5401598,5597174⟩
]

theorem screenB552400Block00160_00192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00160 screenB552400Boundary00192 screenB552400Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 160 screenB552400Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00192_00224 : List CellEndpoint := [
  ⟨5399734,5595362⟩,
  ⟨5397879,5593560⟩,
  ⟨5396034,5591766⟩,
  ⟨5394197,5589980⟩,
  ⟨5392369,5588204⟩,
  ⟨5390550,5586436⟩,
  ⟨5388739,5584676⟩,
  ⟨5386936,5582924⟩,
  ⟨5385143,5581181⟩,
  ⟨5383357,5579446⟩,
  ⟨5381580,5577720⟩,
  ⟨5379811,5576001⟩,
  ⟨5378050,5574290⟩,
  ⟨5376297,5572587⟩,
  ⟨5374552,5570892⟩,
  ⟨5372815,5569204⟩,
  ⟨5371086,5567524⟩,
  ⟨5369364,5565852⟩,
  ⟨5367650,5564187⟩,
  ⟨5365944,5562530⟩,
  ⟨5364245,5560880⟩,
  ⟨5362554,5559238⟩,
  ⟨5360870,5557602⟩,
  ⟨5359193,5555974⟩,
  ⟨5357524,5554353⟩,
  ⟨5355862,5552739⟩,
  ⟨5354207,5551132⟩,
  ⟨5352559,5549532⟩,
  ⟨5350918,5547939⟩,
  ⟨5349284,5546352⟩,
  ⟨5347656,5544772⟩,
  ⟨5346036,5543199⟩
]

theorem screenB552400Block00192_00224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00192 screenB552400Boundary00224 screenB552400Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 192 screenB552400Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00224_00256 : List CellEndpoint := [
  ⟨5344423,5541633⟩,
  ⟨5342816,5540073⟩,
  ⟨5341215,5538520⟩,
  ⟨5339622,5536973⟩,
  ⟨5338035,5535432⟩,
  ⟨5336454,5533898⟩,
  ⟨5334880,5532370⟩,
  ⟨5333312,5530848⟩,
  ⟨5331750,5529333⟩,
  ⟨5330195,5527823⟩,
  ⟨5328646,5526320⟩,
  ⟨5327103,5524823⟩,
  ⟨5325566,5523332⟩,
  ⟨5324035,5521846⟩,
  ⟨5322511,5520367⟩,
  ⟨5320992,5518893⟩,
  ⟨5319479,5517425⟩,
  ⟨5317972,5515963⟩,
  ⟨5316471,5514507⟩,
  ⟨5314975,5513056⟩,
  ⟨5313486,5511611⟩,
  ⟨5312002,5510171⟩,
  ⟨5310523,5508737⟩,
  ⟨5309050,5507308⟩,
  ⟨5307583,5505885⟩,
  ⟨5306121,5504467⟩,
  ⟨5304665,5503055⟩,
  ⟨5303214,5501648⟩,
  ⟨5301769,5500246⟩,
  ⟨5300328,5498849⟩,
  ⟨5298894,5497457⟩,
  ⟨5297464,5496071⟩
]

theorem screenB552400Block00224_00256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00224 screenB552400Boundary00256 screenB552400Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 224 screenB552400Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00256_00288 : List CellEndpoint := [
  ⟨5296040,5494690⟩,
  ⟨5294620,5493313⟩,
  ⟨5293206,5491942⟩,
  ⟨5291797,5490576⟩,
  ⟨5290393,5489215⟩,
  ⟨5288994,5487858⟩,
  ⟨5287600,5486507⟩,
  ⟨5286211,5485160⟩,
  ⟨5284827,5483818⟩,
  ⟨5283448,5482481⟩,
  ⟨5282074,5481149⟩,
  ⟨5280704,5479821⟩,
  ⟨5279339,5478498⟩,
  ⟨5277979,5477179⟩,
  ⟨5276624,5475866⟩,
  ⟨5275273,5474556⟩,
  ⟨5273927,5473252⟩,
  ⟨5272586,5471951⟩,
  ⟨5271249,5470656⟩,
  ⟨5269916,5469364⟩,
  ⟨5268588,5468077⟩,
  ⟨5267265,5466795⟩,
  ⟨5265946,5465517⟩,
  ⟨5264632,5464243⟩,
  ⟨5263321,5462973⟩,
  ⟨5262016,5461708⟩,
  ⟨5260714,5460447⟩,
  ⟨5259417,5459190⟩,
  ⟨5258124,5457937⟩,
  ⟨5256835,5456688⟩,
  ⟨5255551,5455444⟩,
  ⟨5254271,5454203⟩
]

theorem screenB552400Block00256_00288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00256 screenB552400Boundary00288 screenB552400Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 256 screenB552400Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00288_00320 : List CellEndpoint := [
  ⟨5252994,5452967⟩,
  ⟨5251722,5451734⟩,
  ⟨5250454,5450506⟩,
  ⟨5249190,5449281⟩,
  ⟨5247931,5448061⟩,
  ⟨5246675,5446844⟩,
  ⟨5245423,5445632⟩,
  ⟨5244175,5444423⟩,
  ⟨5242931,5443218⟩,
  ⟨5241691,5442017⟩,
  ⟨5240455,5440819⟩,
  ⟨5239222,5439626⟩,
  ⟨5237994,5438436⟩,
  ⟨5236769,5437250⟩,
  ⟨5235548,5436067⟩,
  ⟨5234331,5434888⟩,
  ⟨5233118,5433713⟩,
  ⟨5231908,5432542⟩,
  ⟨5230702,5431374⟩,
  ⟨5229499,5430209⟩,
  ⟨5228301,5429049⟩,
  ⟨5227106,5427891⟩,
  ⟨5225914,5426737⟩,
  ⟨5224726,5425587⟩,
  ⟨5223542,5424440⟩,
  ⟨5222361,5423297⟩,
  ⟨5221184,5422157⟩,
  ⟨5220010,5421020⟩,
  ⟨5218839,5419887⟩,
  ⟨5217672,5418757⟩,
  ⟨5216509,5417631⟩,
  ⟨5215349,5416508⟩
]

theorem screenB552400Block00288_00320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00288 screenB552400Boundary00320 screenB552400Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 288 screenB552400Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00320_00352 : List CellEndpoint := [
  ⟨5214192,5415388⟩,
  ⟨5213038,5414271⟩,
  ⟨5211888,5413158⟩,
  ⟨5210741,5412048⟩,
  ⟨5209598,5410941⟩,
  ⟨5208458,5409837⟩,
  ⟨5207321,5408737⟩,
  ⟨5206187,5407639⟩,
  ⟨5205057,5406545⟩,
  ⟨5203929,5405454⟩,
  ⟨5202805,5404366⟩,
  ⟨5201684,5403281⟩,
  ⟨5200567,5402199⟩,
  ⟨5199452,5401121⟩,
  ⟨5198340,5400045⟩,
  ⟨5197232,5398972⟩,
  ⟨5196127,5397903⟩,
  ⟨5195024,5396836⟩,
  ⟨5193925,5395772⟩,
  ⟨5192829,5394711⟩,
  ⟨5191736,5393653⟩,
  ⟨5190645,5392598⟩,
  ⟨5189558,5391546⟩,
  ⟨5188474,5390497⟩,
  ⟨5187392,5389451⟩,
  ⟨5186314,5388407⟩,
  ⟨5185238,5387366⟩,
  ⟨5184165,5386329⟩,
  ⟨5183096,5385294⟩,
  ⟨5182029,5384261⟩,
  ⟨5180965,5383232⟩,
  ⟨5179903,5382205⟩
]

theorem screenB552400Block00320_00352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00320 screenB552400Boundary00352 screenB552400Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 320 screenB552400Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00352_00384 : List CellEndpoint := [
  ⟨5178845,5381181⟩,
  ⟨5177789,5380160⟩,
  ⟨5176736,5379141⟩,
  ⟨5175686,5378125⟩,
  ⟨5174638,5377112⟩,
  ⟨5173594,5376101⟩,
  ⟨5172552,5375094⟩,
  ⟨5171513,5374088⟩,
  ⟨5170476,5373086⟩,
  ⟨5169442,5372086⟩,
  ⟨5168411,5371088⟩,
  ⟨5167382,5370093⟩,
  ⟨5166356,5369101⟩,
  ⟨5165333,5368111⟩,
  ⟨5164312,5367124⟩,
  ⟨5163294,5366139⟩,
  ⟨5162278,5365157⟩,
  ⟨5161265,5364177⟩,
  ⟨5160255,5363200⟩,
  ⟨5159247,5362225⟩,
  ⟨5158242,5361253⟩,
  ⟨5157239,5360283⟩,
  ⟨5156238,5359316⟩,
  ⟨5155240,5358351⟩,
  ⟨5154245,5357388⟩,
  ⟨5153252,5356428⟩,
  ⟨5152261,5355470⟩,
  ⟨5151273,5354515⟩,
  ⟨5150287,5353562⟩,
  ⟨5149304,5352611⟩,
  ⟨5148323,5351663⟩,
  ⟨5147345,5350717⟩
]

theorem screenB552400Block00352_00384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00352 screenB552400Boundary00384 screenB552400Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 352 screenB552400Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00384_00416 : List CellEndpoint := [
  ⟨5146369,5349773⟩,
  ⟨5145395,5348832⟩,
  ⟨5144423,5347892⟩,
  ⟨5143454,5346955⟩,
  ⟨5142487,5346021⟩,
  ⟨5141523,5345088⟩,
  ⟨5140561,5344158⟩,
  ⟨5139601,5343230⟩,
  ⟨5138643,5342305⟩,
  ⟨5137688,5341381⟩,
  ⟨5136735,5340460⟩,
  ⟨5135784,5339541⟩,
  ⟨5134836,5338624⟩,
  ⟨5133889,5337709⟩,
  ⟨5132945,5336797⟩,
  ⟨5132003,5335886⟩,
  ⟨5131063,5334978⟩,
  ⟨5130126,5334072⟩,
  ⟨5129190,5333168⟩,
  ⟨5128257,5332266⟩,
  ⟨5127326,5331366⟩,
  ⟨5126397,5330468⟩,
  ⟨5125470,5329572⟩,
  ⟨5124545,5328678⟩,
  ⟨5123623,5327787⟩,
  ⟨5122702,5326897⟩,
  ⟨5121784,5326010⟩,
  ⟨5120867,5325124⟩,
  ⟨5119953,5324241⟩,
  ⟨5119041,5323359⟩,
  ⟨5118131,5322480⟩,
  ⟨5117223,5321602⟩
]

theorem screenB552400Block00384_00416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00384 screenB552400Boundary00416 screenB552400Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 384 screenB552400Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00416_00448 : List CellEndpoint := [
  ⟨5116317,5320727⟩,
  ⟨5115412,5319853⟩,
  ⟨5114510,5318981⟩,
  ⟨5113610,5318112⟩,
  ⟨5112712,5317244⟩,
  ⟨5111816,5316378⟩,
  ⟨5110922,5315514⟩,
  ⟨5110030,5314652⟩,
  ⟨5109140,5313792⟩,
  ⟨5108251,5312934⟩,
  ⟨5107365,5312078⟩,
  ⟨5106481,5311223⟩,
  ⟨5105598,5310371⟩,
  ⟨5104718,5309520⟩,
  ⟨5103839,5308671⟩,
  ⟨5102962,5307825⟩,
  ⟨5102087,5306979⟩,
  ⟨5101215,5306136⟩,
  ⟨5100343,5305295⟩,
  ⟨5099474,5304455⟩,
  ⟨5098607,5303617⟩,
  ⟨5097741,5302781⟩,
  ⟨5096877,5301947⟩,
  ⟨5096016,5301114⟩,
  ⟨5095156,5300283⟩,
  ⟨5094297,5299454⟩,
  ⟨5093441,5298627⟩,
  ⟨5092586,5297802⟩,
  ⟨5091733,5296978⟩,
  ⟨5090882,5296156⟩,
  ⟨5090033,5295336⟩,
  ⟨5089185,5294517⟩
]

theorem screenB552400Block00416_00448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00416 screenB552400Boundary00448 screenB552400Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 416 screenB552400Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00448_00480 : List CellEndpoint := [
  ⟨5088340,5293700⟩,
  ⟨5087496,5292885⟩,
  ⟨5086653,5292072⟩,
  ⟨5085813,5291260⟩,
  ⟨5084974,5290450⟩,
  ⟨5084137,5289642⟩,
  ⟨5083301,5288835⟩,
  ⟨5082468,5288030⟩,
  ⟨5081636,5287226⟩,
  ⟨5080805,5286425⟩,
  ⟨5079977,5285625⟩,
  ⟨5079150,5284826⟩,
  ⟨5078325,5284029⟩,
  ⟨5077501,5283234⟩,
  ⟨5076679,5282440⟩,
  ⟨5075859,5281648⟩,
  ⟨5075040,5280858⟩,
  ⟨5074223,5280069⟩,
  ⟨5073408,5279282⟩,
  ⟨5072594,5278496⟩,
  ⟨5071782,5277712⟩,
  ⟨5070971,5276929⟩,
  ⟨5070162,5276148⟩,
  ⟨5069355,5275369⟩,
  ⟨5068549,5274591⟩,
  ⟨5067745,5273815⟩,
  ⟨5066943,5273040⟩,
  ⟨5066141,5272266⟩,
  ⟨5065342,5271495⟩,
  ⟨5064544,5270724⟩,
  ⟨5063748,5269956⟩,
  ⟨5062953,5269188⟩
]

theorem screenB552400Block00448_00480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00448 screenB552400Boundary00480 screenB552400Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 448 screenB552400Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00480_00512 : List CellEndpoint := [
  ⟨5062160,5268423⟩,
  ⟨5061368,5267658⟩,
  ⟨5060578,5266896⟩,
  ⟨5059789,5266134⟩,
  ⟨5059002,5265374⟩,
  ⟨5058216,5264616⟩,
  ⟨5057432,5263859⟩,
  ⟨5056649,5263104⟩,
  ⟨5055868,5262350⟩,
  ⟨5055088,5261597⟩,
  ⟨5054310,5260846⟩,
  ⟨5053533,5260096⟩,
  ⟨5052758,5259348⟩,
  ⟨5051984,5258601⟩,
  ⟨5051212,5257856⟩,
  ⟨5050441,5257112⟩,
  ⟨5049672,5256369⟩,
  ⟨5048904,5255628⟩,
  ⟨5048137,5254888⟩,
  ⟨5047372,5254150⟩,
  ⟨5046608,5253413⟩,
  ⟨5045846,5252677⟩,
  ⟨5045085,5251942⟩,
  ⟨5044325,5251210⟩,
  ⟨5043567,5250478⟩,
  ⟨5042810,5249748⟩,
  ⟨5042055,5249019⟩,
  ⟨5041301,5248291⟩,
  ⟨5040548,5247565⟩,
  ⟨5039797,5246840⟩,
  ⟨5039047,5246117⟩,
  ⟨5038299,5245394⟩
]

theorem screenB552400Block00480_00512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00480 screenB552400Boundary00512 screenB552400Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 480 screenB552400Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00512_00544 : List CellEndpoint := [
  ⟨5037552,5244673⟩,
  ⟨5036806,5243954⟩,
  ⟨5036061,5243236⟩,
  ⟨5035318,5242519⟩,
  ⟨5034577,5241803⟩,
  ⟨5033836,5241089⟩,
  ⟨5033097,5240375⟩,
  ⟨5032359,5239664⟩,
  ⟨5031623,5238953⟩,
  ⟨5030888,5238244⟩,
  ⟨5030154,5237536⟩,
  ⟨5029421,5236829⟩,
  ⟨5028690,5236124⟩,
  ⟨5027960,5235420⟩,
  ⟨5027231,5234717⟩,
  ⟨5026504,5234015⟩,
  ⟨5025778,5233314⟩,
  ⟨5025053,5232615⟩,
  ⟨5024329,5231917⟩,
  ⟨5023607,5231220⟩,
  ⟨5022886,5230525⟩,
  ⟨5022166,5229831⟩,
  ⟨5021448,5229137⟩,
  ⟨5020731,5228446⟩,
  ⟨5020015,5227755⟩,
  ⟨5019300,5227065⟩,
  ⟨5018586,5226377⟩,
  ⟨5017874,5225690⟩,
  ⟨5017163,5225004⟩,
  ⟨5016453,5224319⟩,
  ⟨5015744,5223636⟩,
  ⟨5015037,5222953⟩
]

theorem screenB552400Block00512_00544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00512 screenB552400Boundary00544 screenB552400Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 512 screenB552400Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00544_00576 : List CellEndpoint := [
  ⟨5014330,5222272⟩,
  ⟨5013625,5221592⟩,
  ⟨5012921,5220913⟩,
  ⟨5012219,5220236⟩,
  ⟨5011517,5219559⟩,
  ⟨5010817,5218884⟩,
  ⟨5010118,5218210⟩,
  ⟨5009420,5217536⟩,
  ⟨5008723,5216864⟩,
  ⟨5008028,5216194⟩,
  ⟨5007333,5215524⟩,
  ⟨5006640,5214855⟩,
  ⟨5005948,5214188⟩,
  ⟨5005257,5213522⟩,
  ⟨5004567,5212856⟩,
  ⟨5003878,5212192⟩,
  ⟨5003191,5211529⟩,
  ⟨5002504,5210867⟩,
  ⟨5001819,5210207⟩,
  ⟨5001135,5209547⟩,
  ⟨5000452,5208888⟩,
  ⟨4999770,5208231⟩,
  ⟨4999089,5207574⟩,
  ⟨4998410,5206919⟩,
  ⟨4997731,5206265⟩,
  ⟨4997054,5205612⟩,
  ⟨4996377,5204960⟩,
  ⟨4995702,5204308⟩,
  ⟨4995028,5203658⟩,
  ⟨4994355,5203010⟩,
  ⟨4993683,5202362⟩,
  ⟨4993012,5201715⟩
]

theorem screenB552400Block00544_00576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00544 screenB552400Boundary00576 screenB552400Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 544 screenB552400Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00576_00608 : List CellEndpoint := [
  ⟨4992342,5201069⟩,
  ⟨4991673,5200424⟩,
  ⟨4991006,5199781⟩,
  ⟨4990339,5199138⟩,
  ⟨4989674,5198496⟩,
  ⟨4989009,5197856⟩,
  ⟨4988346,5197216⟩,
  ⟨4987683,5196578⟩,
  ⟨4987022,5195940⟩,
  ⟨4986362,5195304⟩,
  ⟨4985703,5194668⟩,
  ⟨4985045,5194034⟩,
  ⟨4984387,5193400⟩,
  ⟨4983731,5192768⟩,
  ⟨4983076,5192136⟩,
  ⟨4982422,5191506⟩,
  ⟨4981769,5190877⟩,
  ⟨4981117,5190248⟩,
  ⟨4980466,5189621⟩,
  ⟨4979816,5188994⟩,
  ⟨4979167,5188369⟩,
  ⟨4978519,5187744⟩,
  ⟨4977872,5187120⟩,
  ⟨4977227,5186498⟩,
  ⟨4976582,5185876⟩,
  ⟨4975938,5185256⟩,
  ⟨4975295,5184636⟩,
  ⟨4974653,5184017⟩,
  ⟨4974012,5183399⟩,
  ⟨4973372,5182783⟩,
  ⟨4972733,5182167⟩,
  ⟨4972095,5181552⟩
]

theorem screenB552400Block00576_00608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00576 screenB552400Boundary00608 screenB552400Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 576 screenB552400Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00608_00640 : List CellEndpoint := [
  ⟨4971458,5180938⟩,
  ⟨4970822,5180325⟩,
  ⟨4970186,5179713⟩,
  ⟨4969552,5179101⟩,
  ⟨4968919,5178491⟩,
  ⟨4968287,5177882⟩,
  ⟨4967655,5177274⟩,
  ⟨4967025,5176666⟩,
  ⟨4966396,5176060⟩,
  ⟨4965767,5175454⟩,
  ⟨4965140,5174849⟩,
  ⟨4964513,5174245⟩,
  ⟨4963888,5173642⟩,
  ⟨4963263,5173041⟩,
  ⟨4962639,5172439⟩,
  ⟨4962016,5171839⟩,
  ⟨4961394,5171240⟩,
  ⟨4960773,5170642⟩,
  ⟨4960153,5170044⟩,
  ⟨4959534,5169447⟩,
  ⟨4958916,5168852⟩,
  ⟨4958298,5168257⟩,
  ⟨4957682,5167663⟩,
  ⟨4957067,5167070⟩,
  ⟨4956452,5166478⟩,
  ⟨4955838,5165886⟩,
  ⟨4955225,5165296⟩,
  ⟨4954613,5164706⟩,
  ⟨4954002,5164118⟩,
  ⟨4953392,5163530⟩,
  ⟨4952783,5162943⟩,
  ⟨4952175,5162357⟩
]

theorem screenB552400Block00608_00640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00608 screenB552400Boundary00640 screenB552400Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 608 screenB552400Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00640_00672 : List CellEndpoint := [
  ⟨4951567,5161771⟩,
  ⟨4950960,5161187⟩,
  ⟨4950355,5160603⟩,
  ⟨4949750,5160021⟩,
  ⟨4949146,5159439⟩,
  ⟨4948543,5158858⟩,
  ⟨4947940,5158277⟩,
  ⟨4947339,5157698⟩,
  ⟨4946738,5157119⟩,
  ⟨4946139,5156542⟩,
  ⟨4945540,5155965⟩,
  ⟨4944942,5155389⟩,
  ⟨4944345,5154814⟩,
  ⟨4943748,5154239⟩,
  ⟨4943153,5153666⟩,
  ⟨4942558,5153093⟩,
  ⟨4941965,5152521⟩,
  ⟨4941372,5151950⟩,
  ⟨4940779,5151379⟩,
  ⟨4940188,5150810⟩,
  ⟨4939598,5150241⟩,
  ⟨4939008,5149673⟩,
  ⟨4938419,5149106⟩,
  ⟨4937831,5148540⟩,
  ⟨4937244,5147974⟩,
  ⟨4936658,5147409⟩,
  ⟨4936072,5146845⟩,
  ⟨4935488,5146282⟩,
  ⟨4934904,5145720⟩,
  ⟨4934321,5145158⟩,
  ⟨4933738,5144597⟩,
  ⟨4933157,5144037⟩
]

theorem screenB552400Block00640_00672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00640 screenB552400Boundary00672 screenB552400Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 640 screenB552400Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00672_00704 : List CellEndpoint := [
  ⟨4932576,5143478⟩,
  ⟨4931996,5142920⟩,
  ⟨4931417,5142362⟩,
  ⟨4930839,5141805⟩,
  ⟨4930262,5141249⟩,
  ⟨4929685,5140693⟩,
  ⟨4929109,5140139⟩,
  ⟨4928534,5139585⟩,
  ⟨4927959,5139032⟩,
  ⟨4927386,5138480⟩,
  ⟨4926813,5137928⟩,
  ⟨4926241,5137377⟩,
  ⟨4925670,5136827⟩,
  ⟨4925099,5136278⟩,
  ⟨4924530,5135729⟩,
  ⟨4923961,5135181⟩,
  ⟨4923393,5134634⟩,
  ⟨4922825,5134088⟩,
  ⟨4922259,5133542⟩,
  ⟨4921693,5132997⟩,
  ⟨4921128,5132453⟩,
  ⟨4920563,5131909⟩,
  ⟨4920000,5131367⟩,
  ⟨4919437,5130825⟩,
  ⟨4918875,5130284⟩,
  ⟨4918313,5129743⟩,
  ⟨4917753,5129203⟩,
  ⟨4917193,5128664⟩,
  ⟨4916634,5128126⟩,
  ⟨4916075,5127588⟩,
  ⟨4915517,5127051⟩,
  ⟨4914961,5126515⟩
]

theorem screenB552400Block00672_00704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00672 screenB552400Boundary00704 screenB552400Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 672 screenB552400Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00704_00736 : List CellEndpoint := [
  ⟨4914404,5125979⟩,
  ⟨4913849,5125445⟩,
  ⟨4913294,5124910⟩,
  ⟨4912740,5124377⟩,
  ⟨4912187,5123844⟩,
  ⟨4911634,5123312⟩,
  ⟨4911082,5122781⟩,
  ⟨4910531,5122250⟩,
  ⟨4909981,5121720⟩,
  ⟨4909431,5121191⟩,
  ⟨4908882,5120663⟩,
  ⟨4908334,5120135⟩,
  ⟨4907786,5119608⟩,
  ⟨4907239,5119081⟩,
  ⟨4906693,5118555⟩,
  ⟨4906148,5118030⟩,
  ⟨4905603,5117506⟩,
  ⟨4905059,5116982⟩,
  ⟨4904515,5116459⟩,
  ⟨4903973,5115937⟩,
  ⟨4903431,5115415⟩,
  ⟨4902890,5114894⟩,
  ⟨4902349,5114374⟩,
  ⟨4901809,5113854⟩,
  ⟨4901270,5113335⟩,
  ⟨4900731,5112816⟩,
  ⟨4900193,5112299⟩,
  ⟨4899656,5111782⟩,
  ⟨4899120,5111265⟩,
  ⟨4898584,5110749⟩,
  ⟨4898049,5110234⟩,
  ⟨4897514,5109720⟩
]

theorem screenB552400Block00704_00736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00704 screenB552400Boundary00736 screenB552400Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 704 screenB552400Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00736_00768 : List CellEndpoint := [
  ⟨4896980,5109206⟩,
  ⟨4896447,5108693⟩,
  ⟨4895915,5108180⟩,
  ⟨4895383,5107669⟩,
  ⟨4894852,5107157⟩,
  ⟨4894321,5106647⟩,
  ⟨4893792,5106137⟩,
  ⟨4893263,5105628⟩,
  ⟨4892734,5105119⟩,
  ⟨4892206,5104611⟩,
  ⟨4891679,5104104⟩,
  ⟨4891152,5103597⟩,
  ⟨4890627,5103091⟩,
  ⟨4890101,5102585⟩,
  ⟨4889577,5102080⟩,
  ⟨4889053,5101576⟩,
  ⟨4888530,5101073⟩,
  ⟨4888007,5100570⟩,
  ⟨4887485,5100067⟩,
  ⟨4886964,5099565⟩,
  ⟨4886443,5099064⟩,
  ⟨4885923,5098564⟩,
  ⟨4885403,5098064⟩,
  ⟨4884884,5097565⟩,
  ⟨4884366,5097066⟩,
  ⟨4883849,5096568⟩,
  ⟨4883332,5096070⟩,
  ⟨4882815,5095574⟩,
  ⟨4882300,5095077⟩,
  ⟨4881785,5094582⟩,
  ⟨4881270,5094087⟩,
  ⟨4880756,5093592⟩
]

theorem screenB552400Block00736_00768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00736 screenB552400Boundary00768 screenB552400Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 736 screenB552400Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00768_00800 : List CellEndpoint := [
  ⟨4880243,5093098⟩,
  ⟨4879731,5092605⟩,
  ⟨4879219,5092113⟩,
  ⟨4878707,5091621⟩,
  ⟨4878196,5091129⟩,
  ⟨4877686,5090638⟩,
  ⟨4877177,5090148⟩,
  ⟨4876668,5089658⟩,
  ⟨4876160,5089169⟩,
  ⟨4875652,5088681⟩,
  ⟨4875145,5088193⟩,
  ⟨4874638,5087705⟩,
  ⟨4874132,5087219⟩,
  ⟨4873627,5086733⟩,
  ⟨4873122,5086247⟩,
  ⟨4872618,5085762⟩,
  ⟨4872115,5085278⟩,
  ⟨4871612,5084794⟩,
  ⟨4871109,5084310⟩,
  ⟨4870608,5083828⟩,
  ⟨4870106,5083345⟩,
  ⟨4869606,5082864⟩,
  ⟨4869106,5082383⟩,
  ⟨4868607,5081902⟩,
  ⟨4868108,5081423⟩,
  ⟨4867609,5080943⟩,
  ⟨4867112,5080464⟩,
  ⟨4866615,5079986⟩,
  ⟨4866118,5079509⟩,
  ⟨4865622,5079032⟩,
  ⟨4865127,5078555⟩,
  ⟨4864632,5078079⟩
]

theorem screenB552400Block00768_00800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00768 screenB552400Boundary00800 screenB552400Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 768 screenB552400Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00800_00832 : List CellEndpoint := [
  ⟨4864138,5077604⟩,
  ⟨4863644,5077129⟩,
  ⟨4863151,5076654⟩,
  ⟨4862659,5076181⟩,
  ⟨4862167,5075707⟩,
  ⟨4861675,5075235⟩,
  ⟨4861185,5074763⟩,
  ⟨4860694,5074291⟩,
  ⟨4860205,5073820⟩,
  ⟨4859716,5073350⟩,
  ⟨4859227,5072880⟩,
  ⟨4858739,5072410⟩,
  ⟨4858252,5071941⟩,
  ⟨4857765,5071473⟩,
  ⟨4857278,5071005⟩,
  ⟨4856792,5070538⟩,
  ⟨4856307,5070071⟩,
  ⟨4855822,5069605⟩,
  ⟨4855338,5069139⟩,
  ⟨4854855,5068674⟩,
  ⟨4854372,5068210⟩,
  ⟨4853889,5067745⟩,
  ⟨4853407,5067282⟩,
  ⟨4852926,5066819⟩,
  ⟨4852445,5066356⟩,
  ⟨4851964,5065894⟩,
  ⟨4851485,5065433⟩,
  ⟨4851005,5064972⟩,
  ⟨4850527,5064511⟩,
  ⟨4850048,5064052⟩,
  ⟨4849571,5063592⟩,
  ⟨4849094,5063133⟩
]

theorem screenB552400Block00800_00832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00800 screenB552400Boundary00832 screenB552400Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 800 screenB552400Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00832_00864 : List CellEndpoint := [
  ⟨4848617,5062675⟩,
  ⟨4848141,5062217⟩,
  ⟨4847665,5061760⟩,
  ⟨4847190,5061303⟩,
  ⟨4846716,5060846⟩,
  ⟨4846242,5060391⟩,
  ⟨4845768,5059935⟩,
  ⟨4845295,5059480⟩,
  ⟨4844823,5059026⟩,
  ⟨4844351,5058572⟩,
  ⟨4843880,5058119⟩,
  ⟨4843409,5057666⟩,
  ⟨4842938,5057214⟩,
  ⟨4842468,5056762⟩,
  ⟨4841999,5056311⟩,
  ⟨4841530,5055860⟩,
  ⟨4841062,5055410⟩,
  ⟨4840594,5054960⟩,
  ⟨4840127,5054510⟩,
  ⟨4839660,5054062⟩,
  ⟨4839194,5053613⟩,
  ⟨4838728,5053165⟩,
  ⟨4838263,5052718⟩,
  ⟨4837798,5052271⟩,
  ⟨4837334,5051825⟩,
  ⟨4836870,5051379⟩,
  ⟨4836407,5050933⟩,
  ⟨4835944,5050488⟩,
  ⟨4835482,5050044⟩,
  ⟨4835020,5049600⟩,
  ⟨4834558,5049156⟩,
  ⟨4834098,5048713⟩
]

theorem screenB552400Block00832_00864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00832 screenB552400Boundary00864 screenB552400Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 832 screenB552400Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00864_00896 : List CellEndpoint := [
  ⟨4833637,5048271⟩,
  ⟨4833178,5047829⟩,
  ⟨4832718,5047387⟩,
  ⟨4832259,5046946⟩,
  ⟨4831801,5046505⟩,
  ⟨4831343,5046065⟩,
  ⟨4830886,5045625⟩,
  ⟨4830429,5045186⟩,
  ⟨4829972,5044747⟩,
  ⟨4829517,5044309⟩,
  ⟨4829061,5043871⟩,
  ⟨4828606,5043434⟩,
  ⟨4828152,5042997⟩,
  ⟨4827698,5042560⟩,
  ⟨4827244,5042124⟩,
  ⟨4826791,5041689⟩,
  ⟨4826339,5041253⟩,
  ⟨4825886,5040819⟩,
  ⟨4825435,5040385⟩,
  ⟨4824984,5039951⟩,
  ⟨4824533,5039518⟩,
  ⟨4824083,5039085⟩,
  ⟨4823633,5038653⟩,
  ⟨4823184,5038221⟩,
  ⟨4822735,5037789⟩,
  ⟨4822287,5037358⟩,
  ⟨4821839,5036928⟩,
  ⟨4821391,5036498⟩,
  ⟨4820944,5036068⟩,
  ⟨4820498,5035639⟩,
  ⟨4820052,5035210⟩,
  ⟨4819606,5034782⟩
]

theorem screenB552400Block00864_00896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00864 screenB552400Boundary00896 screenB552400Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 864 screenB552400Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00896_00928 : List CellEndpoint := [
  ⟨4819161,5034354⟩,
  ⟨4818716,5033927⟩,
  ⟨4818272,5033500⟩,
  ⟨4817828,5033073⟩,
  ⟨4817385,5032647⟩,
  ⟨4816942,5032221⟩,
  ⟨4816500,5031796⟩,
  ⟨4816058,5031371⟩,
  ⟨4815617,5030947⟩,
  ⟨4815176,5030523⟩,
  ⟨4814735,5030100⟩,
  ⟨4814295,5029677⟩,
  ⟨4813855,5029254⟩,
  ⟨4813416,5028832⟩,
  ⟨4812977,5028410⟩,
  ⟨4812539,5027989⟩,
  ⟨4812101,5027568⟩,
  ⟨4811663,5027147⟩,
  ⟨4811226,5026727⟩,
  ⟨4810790,5026308⟩,
  ⟨4810354,5025889⟩,
  ⟨4809918,5025470⟩,
  ⟨4809483,5025052⟩,
  ⟨4809048,5024634⟩,
  ⟨4808613,5024216⟩,
  ⟨4808180,5023799⟩,
  ⟨4807746,5023383⟩,
  ⟨4807313,5022966⟩,
  ⟨4806880,5022551⟩,
  ⟨4806448,5022135⟩,
  ⟨4806016,5021720⟩,
  ⟨4805585,5021306⟩
]

theorem screenB552400Block00896_00928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00896 screenB552400Boundary00928 screenB552400Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 896 screenB552400Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00928_00960 : List CellEndpoint := [
  ⟨4805154,5020892⟩,
  ⟨4804723,5020478⟩,
  ⟨4804293,5020064⟩,
  ⟨4803864,5019652⟩,
  ⟨4803434,5019239⟩,
  ⟨4803006,5018827⟩,
  ⟨4802577,5018415⟩,
  ⟨4802149,5018004⟩,
  ⟨4801722,5017593⟩,
  ⟨4801295,5017183⟩,
  ⟨4800868,5016773⟩,
  ⟨4800442,5016363⟩,
  ⟨4800016,5015954⟩,
  ⟨4799590,5015545⟩,
  ⟨4799165,5015137⟩,
  ⟨4798741,5014729⟩,
  ⟨4798317,5014321⟩,
  ⟨4797893,5013914⟩,
  ⟨4797469,5013507⟩,
  ⟨4797046,5013101⟩,
  ⟨4796624,5012695⟩,
  ⟨4796202,5012289⟩,
  ⟨4795780,5011884⟩,
  ⟨4795359,5011479⟩,
  ⟨4794938,5011075⟩,
  ⟨4794517,5010671⟩,
  ⟨4794097,5010267⟩,
  ⟨4793678,5009864⟩,
  ⟨4793258,5009461⟩,
  ⟨4792839,5009058⟩,
  ⟨4792421,5008656⟩,
  ⟨4792003,5008255⟩
]

theorem screenB552400Block00928_00960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00928 screenB552400Boundary00960 screenB552400Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 928 screenB552400Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00960_00992 : List CellEndpoint := [
  ⟨4791585,5007853⟩,
  ⟨4791168,5007453⟩,
  ⟨4790751,5007052⟩,
  ⟨4790335,5006652⟩,
  ⟨4789918,5006252⟩,
  ⟨4789503,5005853⟩,
  ⟨4789087,5005454⟩,
  ⟨4788673,5005055⟩,
  ⟨4788258,5004657⟩,
  ⟨4787844,5004259⟩,
  ⟨4787430,5003862⟩,
  ⟨4787017,5003465⟩,
  ⟨4786604,5003068⟩,
  ⟨4786192,5002672⟩,
  ⟨4785779,5002276⟩,
  ⟨4785368,5001880⟩,
  ⟨4784956,5001485⟩,
  ⟨4784545,5001090⟩,
  ⟨4784135,5000696⟩,
  ⟨4783725,5000302⟩,
  ⟨4783315,4999908⟩,
  ⟨4782905,4999515⟩,
  ⟨4782496,4999122⟩,
  ⟨4782088,4998729⟩,
  ⟨4781679,4998337⟩,
  ⟨4781271,4997945⟩,
  ⟨4780864,4997554⟩,
  ⟨4780457,4997163⟩,
  ⟨4780050,4996772⟩,
  ⟨4779644,4996382⟩,
  ⟨4779238,4995992⟩,
  ⟨4778832,4995602⟩
]

theorem screenB552400Block00960_00992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00960 screenB552400Boundary00992 screenB552400Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 960 screenB552400Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00992_01024 : List CellEndpoint := [
  ⟨4778427,4995213⟩,
  ⟨4778022,4994824⟩,
  ⟨4777618,4994435⟩,
  ⟨4777213,4994047⟩,
  ⟨4776810,4993659⟩,
  ⟨4776406,4993272⟩,
  ⟨4776003,4992885⟩,
  ⟨4775601,4992498⟩,
  ⟨4775198,4992112⟩,
  ⟨4774797,4991726⟩,
  ⟨4774395,4991340⟩,
  ⟨4773994,4990955⟩,
  ⟨4773593,4990570⟩,
  ⟨4773193,4990185⟩,
  ⟨4772793,4989801⟩,
  ⟨4772393,4989417⟩,
  ⟨4771994,4989034⟩,
  ⟨4771595,4988651⟩,
  ⟨4771196,4988268⟩,
  ⟨4770798,4987885⟩,
  ⟨4770400,4987503⟩,
  ⟨4770003,4987121⟩,
  ⟨4769605,4986740⟩,
  ⟨4769209,4986359⟩,
  ⟨4768812,4985978⟩,
  ⟨4768416,4985598⟩,
  ⟨4768021,4985218⟩,
  ⟨4767625,4984838⟩,
  ⟨4767230,4984459⟩,
  ⟨4766836,4984080⟩,
  ⟨4766441,4983701⟩,
  ⟨4766047,4983323⟩
]

theorem screenB552400Block00992_01024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00992 screenB552400Boundary01024 screenB552400Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 992 screenB552400Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows00000_00064 : List CellEndpoint := screenB552400Rows00000_00032++screenB552400Rows00032_00064
theorem screenB552400Block00000_00064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary00064 screenB552400Rows00000_00064 :=
  screenB552400Block00000_00032.append screenB552400Block00032_00064

def screenB552400Rows00064_00128 : List CellEndpoint := screenB552400Rows00064_00096++screenB552400Rows00096_00128
theorem screenB552400Block00064_00128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00064 screenB552400Boundary00128 screenB552400Rows00064_00128 :=
  screenB552400Block00064_00096.append screenB552400Block00096_00128

def screenB552400Rows00000_00128 : List CellEndpoint := screenB552400Rows00000_00064++screenB552400Rows00064_00128
theorem screenB552400Block00000_00128 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary00128 screenB552400Rows00000_00128 :=
  screenB552400Block00000_00064.append screenB552400Block00064_00128

def screenB552400Rows00128_00192 : List CellEndpoint := screenB552400Rows00128_00160++screenB552400Rows00160_00192
theorem screenB552400Block00128_00192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00128 screenB552400Boundary00192 screenB552400Rows00128_00192 :=
  screenB552400Block00128_00160.append screenB552400Block00160_00192

def screenB552400Rows00192_00256 : List CellEndpoint := screenB552400Rows00192_00224++screenB552400Rows00224_00256
theorem screenB552400Block00192_00256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00192 screenB552400Boundary00256 screenB552400Rows00192_00256 :=
  screenB552400Block00192_00224.append screenB552400Block00224_00256

def screenB552400Rows00128_00256 : List CellEndpoint := screenB552400Rows00128_00192++screenB552400Rows00192_00256
theorem screenB552400Block00128_00256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00128 screenB552400Boundary00256 screenB552400Rows00128_00256 :=
  screenB552400Block00128_00192.append screenB552400Block00192_00256

def screenB552400Rows00000_00256 : List CellEndpoint := screenB552400Rows00000_00128++screenB552400Rows00128_00256
theorem screenB552400Block00000_00256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary00256 screenB552400Rows00000_00256 :=
  screenB552400Block00000_00128.append screenB552400Block00128_00256

def screenB552400Rows00256_00320 : List CellEndpoint := screenB552400Rows00256_00288++screenB552400Rows00288_00320
theorem screenB552400Block00256_00320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00256 screenB552400Boundary00320 screenB552400Rows00256_00320 :=
  screenB552400Block00256_00288.append screenB552400Block00288_00320

def screenB552400Rows00320_00384 : List CellEndpoint := screenB552400Rows00320_00352++screenB552400Rows00352_00384
theorem screenB552400Block00320_00384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00320 screenB552400Boundary00384 screenB552400Rows00320_00384 :=
  screenB552400Block00320_00352.append screenB552400Block00352_00384

def screenB552400Rows00256_00384 : List CellEndpoint := screenB552400Rows00256_00320++screenB552400Rows00320_00384
theorem screenB552400Block00256_00384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00256 screenB552400Boundary00384 screenB552400Rows00256_00384 :=
  screenB552400Block00256_00320.append screenB552400Block00320_00384

def screenB552400Rows00384_00448 : List CellEndpoint := screenB552400Rows00384_00416++screenB552400Rows00416_00448
theorem screenB552400Block00384_00448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00384 screenB552400Boundary00448 screenB552400Rows00384_00448 :=
  screenB552400Block00384_00416.append screenB552400Block00416_00448

def screenB552400Rows00448_00512 : List CellEndpoint := screenB552400Rows00448_00480++screenB552400Rows00480_00512
theorem screenB552400Block00448_00512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00448 screenB552400Boundary00512 screenB552400Rows00448_00512 :=
  screenB552400Block00448_00480.append screenB552400Block00480_00512

def screenB552400Rows00384_00512 : List CellEndpoint := screenB552400Rows00384_00448++screenB552400Rows00448_00512
theorem screenB552400Block00384_00512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00384 screenB552400Boundary00512 screenB552400Rows00384_00512 :=
  screenB552400Block00384_00448.append screenB552400Block00448_00512

def screenB552400Rows00256_00512 : List CellEndpoint := screenB552400Rows00256_00384++screenB552400Rows00384_00512
theorem screenB552400Block00256_00512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00256 screenB552400Boundary00512 screenB552400Rows00256_00512 :=
  screenB552400Block00256_00384.append screenB552400Block00384_00512

def screenB552400Rows00000_00512 : List CellEndpoint := screenB552400Rows00000_00256++screenB552400Rows00256_00512
theorem screenB552400Block00000_00512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary00512 screenB552400Rows00000_00512 :=
  screenB552400Block00000_00256.append screenB552400Block00256_00512

def screenB552400Rows00512_00576 : List CellEndpoint := screenB552400Rows00512_00544++screenB552400Rows00544_00576
theorem screenB552400Block00512_00576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00512 screenB552400Boundary00576 screenB552400Rows00512_00576 :=
  screenB552400Block00512_00544.append screenB552400Block00544_00576

def screenB552400Rows00576_00640 : List CellEndpoint := screenB552400Rows00576_00608++screenB552400Rows00608_00640
theorem screenB552400Block00576_00640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00576 screenB552400Boundary00640 screenB552400Rows00576_00640 :=
  screenB552400Block00576_00608.append screenB552400Block00608_00640

def screenB552400Rows00512_00640 : List CellEndpoint := screenB552400Rows00512_00576++screenB552400Rows00576_00640
theorem screenB552400Block00512_00640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00512 screenB552400Boundary00640 screenB552400Rows00512_00640 :=
  screenB552400Block00512_00576.append screenB552400Block00576_00640

def screenB552400Rows00640_00704 : List CellEndpoint := screenB552400Rows00640_00672++screenB552400Rows00672_00704
theorem screenB552400Block00640_00704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00640 screenB552400Boundary00704 screenB552400Rows00640_00704 :=
  screenB552400Block00640_00672.append screenB552400Block00672_00704

def screenB552400Rows00704_00768 : List CellEndpoint := screenB552400Rows00704_00736++screenB552400Rows00736_00768
theorem screenB552400Block00704_00768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00704 screenB552400Boundary00768 screenB552400Rows00704_00768 :=
  screenB552400Block00704_00736.append screenB552400Block00736_00768

def screenB552400Rows00640_00768 : List CellEndpoint := screenB552400Rows00640_00704++screenB552400Rows00704_00768
theorem screenB552400Block00640_00768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00640 screenB552400Boundary00768 screenB552400Rows00640_00768 :=
  screenB552400Block00640_00704.append screenB552400Block00704_00768

def screenB552400Rows00512_00768 : List CellEndpoint := screenB552400Rows00512_00640++screenB552400Rows00640_00768
theorem screenB552400Block00512_00768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00512 screenB552400Boundary00768 screenB552400Rows00512_00768 :=
  screenB552400Block00512_00640.append screenB552400Block00640_00768

def screenB552400Rows00768_00832 : List CellEndpoint := screenB552400Rows00768_00800++screenB552400Rows00800_00832
theorem screenB552400Block00768_00832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00768 screenB552400Boundary00832 screenB552400Rows00768_00832 :=
  screenB552400Block00768_00800.append screenB552400Block00800_00832

def screenB552400Rows00832_00896 : List CellEndpoint := screenB552400Rows00832_00864++screenB552400Rows00864_00896
theorem screenB552400Block00832_00896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00832 screenB552400Boundary00896 screenB552400Rows00832_00896 :=
  screenB552400Block00832_00864.append screenB552400Block00864_00896

def screenB552400Rows00768_00896 : List CellEndpoint := screenB552400Rows00768_00832++screenB552400Rows00832_00896
theorem screenB552400Block00768_00896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00768 screenB552400Boundary00896 screenB552400Rows00768_00896 :=
  screenB552400Block00768_00832.append screenB552400Block00832_00896

def screenB552400Rows00896_00960 : List CellEndpoint := screenB552400Rows00896_00928++screenB552400Rows00928_00960
theorem screenB552400Block00896_00960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00896 screenB552400Boundary00960 screenB552400Rows00896_00960 :=
  screenB552400Block00896_00928.append screenB552400Block00928_00960

def screenB552400Rows00960_01024 : List CellEndpoint := screenB552400Rows00960_00992++screenB552400Rows00992_01024
theorem screenB552400Block00960_01024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00960 screenB552400Boundary01024 screenB552400Rows00960_01024 :=
  screenB552400Block00960_00992.append screenB552400Block00992_01024

def screenB552400Rows00896_01024 : List CellEndpoint := screenB552400Rows00896_00960++screenB552400Rows00960_01024
theorem screenB552400Block00896_01024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00896 screenB552400Boundary01024 screenB552400Rows00896_01024 :=
  screenB552400Block00896_00960.append screenB552400Block00960_01024

def screenB552400Rows00768_01024 : List CellEndpoint := screenB552400Rows00768_00896++screenB552400Rows00896_01024
theorem screenB552400Block00768_01024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00768 screenB552400Boundary01024 screenB552400Rows00768_01024 :=
  screenB552400Block00768_00896.append screenB552400Block00896_01024

def screenB552400Rows00512_01024 : List CellEndpoint := screenB552400Rows00512_00768++screenB552400Rows00768_01024
theorem screenB552400Block00512_01024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00512 screenB552400Boundary01024 screenB552400Rows00512_01024 :=
  screenB552400Block00512_00768.append screenB552400Block00768_01024

def screenB552400Rows00000_01024 : List CellEndpoint := screenB552400Rows00000_00512++screenB552400Rows00512_01024
theorem screenB552400Block00000_01024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary01024 screenB552400Rows00000_01024 :=
  screenB552400Block00000_00512.append screenB552400Block00512_01024

end V8.RealModel.ScreenGrid
