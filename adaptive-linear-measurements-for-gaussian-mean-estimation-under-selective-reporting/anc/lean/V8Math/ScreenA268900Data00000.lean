import V8Math.ScreenA268900Parameters
import V8Math.ScreenA268900BoolTrial
import V8Math.ScreenA268900MomentTrial
import V8Math.ScreenGridScanMoments

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows00000_00032 : List CellEndpoint := [
  ⟨6942344,8000000⟩,
  ⟨6743836,7095864⟩,
  ⟨6625070,6901605⟩,
  ⟨6539552,6785493⟩,
  ⟨6472473,6701938⟩,
  ⟨6417168,6636433⟩,
  ⟨6370050,6582448⟩,
  ⟨6328963,6536471⟩,
  ⟨6292510,6496392⟩,
  ⟨6259729,6460842⟩,
  ⟨6229934,6428882⟩,
  ⟨6202613,6399840⟩,
  ⟨6177379,6373215⟩,
  ⟨6153928,6348629⟩,
  ⟨6132019,6325784⟩,
  ⟨6111457,6304445⟩,
  ⟨6092081,6284421⟩,
  ⟨6073760,6265556⟩,
  ⟨6056380,6247720⟩,
  ⟨6039849,6230803⟩,
  ⟨6024084,6214714⟩,
  ⟨6009016,6199373⟩,
  ⟨5994584,6184712⟩,
  ⟨5980735,6170671⟩,
  ⟨5967424,6157200⟩,
  ⟨5954607,6144252⟩,
  ⟨5942250,6131788⟩,
  ⟨5930319,6119771⟩,
  ⟨5918785,6108170⟩,
  ⟨5907622,6096956⟩,
  ⟨5896805,6086104⟩,
  ⟨5886315,6075590⟩
]

theorem screenA268900Block00000_00032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00000 screenA268900Boundary00032 screenA268900Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · rw [show screenA268900Parameters.tail = cachedTailMicros from funext balancedTailMicros_eq,
      show screenA268900Parameters.gain = gain150Cap138 from funext balancedGain150_eq]
    exact screenA268900BoolTrial_checked
  · decide +kernel
  · exact screenA268900MomentTrial_checked

def screenA268900Rows00032_00064 : List CellEndpoint := [
  ⟨5876130,6065394⟩,
  ⟨5866233,6055495⟩,
  ⟨5856608,6045878⟩,
  ⟨5847239,6036525⟩,
  ⟨5838114,6027422⟩,
  ⟨5829219,6018557⟩,
  ⟨5820543,6009915⟩,
  ⟨5812074,6001487⟩,
  ⟨5803804,5993262⟩,
  ⟨5795722,5985229⟩,
  ⟨5787819,5977380⟩,
  ⟨5780089,5969706⟩,
  ⟨5772523,5962200⟩,
  ⟨5765114,5954853⟩,
  ⟨5757855,5947660⟩,
  ⟨5750741,5940613⟩,
  ⟨5743766,5933707⟩,
  ⟨5736924,5926936⟩,
  ⟨5730210,5920295⟩,
  ⟨5723618,5913778⟩,
  ⟨5717146,5907382⟩,
  ⟨5710788,5901100⟩,
  ⟨5704539,5894930⟩,
  ⟨5698398,5888868⟩,
  ⟨5692358,5882908⟩,
  ⟨5686418,5877049⟩,
  ⟨5680574,5871286⟩,
  ⟨5674822,5865616⟩,
  ⟨5669160,5860037⟩,
  ⟨5663585,5854545⟩,
  ⟨5658094,5849137⟩,
  ⟨5652685,5843811⟩
]

theorem screenA268900Block00032_00064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00032 screenA268900Boundary00064 screenA268900Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00064_00096 : List CellEndpoint := [
  ⟨5647355,5838565⟩,
  ⟨5642101,5833396⟩,
  ⟨5636922,5828301⟩,
  ⟨5631815,5823279⟩,
  ⟨5626778,5818327⟩,
  ⟨5621810,5813443⟩,
  ⟨5616908,5808626⟩,
  ⟨5612071,5803874⟩,
  ⟨5607297,5799185⟩,
  ⟨5602584,5794556⟩,
  ⟨5597930,5789987⟩,
  ⟨5593335,5785477⟩,
  ⟨5588796,5781022⟩,
  ⟨5584312,5776623⟩,
  ⟨5579882,5772277⟩,
  ⟨5575504,5767984⟩,
  ⟨5571178,5763742⟩,
  ⟨5566902,5759549⟩,
  ⟨5562674,5755405⟩,
  ⟨5558494,5751309⟩,
  ⟨5554361,5747259⟩,
  ⟨5550273,5743254⟩,
  ⟨5546229,5739293⟩,
  ⟨5542230,5735376⟩,
  ⟨5538272,5731501⟩,
  ⟨5534356,5727667⟩,
  ⟨5530481,5723874⟩,
  ⟨5526646,5720120⟩,
  ⟨5522849,5716405⟩,
  ⟨5519091,5712728⟩,
  ⟨5515371,5709088⟩,
  ⟨5511686,5705485⟩
]

theorem screenA268900Block00064_00096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00064 screenA268900Boundary00096 screenA268900Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00096_00128 : List CellEndpoint := [
  ⟨5508038,5701917⟩,
  ⟨5504425,5698383⟩,
  ⟨5500847,5694885⟩,
  ⟨5497302,5691419⟩,
  ⟨5493790,5687987⟩,
  ⟨5490311,5684586⟩,
  ⟨5486864,5681218⟩,
  ⟨5483448,5677880⟩,
  ⟨5480063,5674573⟩,
  ⟨5476708,5671295⟩,
  ⟨5473382,5668047⟩,
  ⟨5470086,5664828⟩,
  ⟨5466818,5661637⟩,
  ⟨5463578,5658474⟩,
  ⟨5460366,5655337⟩,
  ⟨5457180,5652228⟩,
  ⟨5454022,5649145⟩,
  ⟨5450889,5646088⟩,
  ⟨5447782,5643056⟩,
  ⟨5444701,5640049⟩,
  ⟨5441644,5637067⟩,
  ⟨5438612,5634108⟩,
  ⟨5435603,5631174⟩,
  ⟨5432618,5628263⟩,
  ⟨5429657,5625374⟩,
  ⟨5426718,5622509⟩,
  ⟨5423802,5619665⟩,
  ⟨5420908,5616844⟩,
  ⟨5418036,5614044⟩,
  ⟨5415186,5611265⟩,
  ⟨5412356,5608507⟩,
  ⟨5409547,5605770⟩
]

theorem screenA268900Block00096_00128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00096 screenA268900Boundary00128 screenA268900Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00128_00160 : List CellEndpoint := [
  ⟨5406759,5603052⟩,
  ⟨5403991,5600355⟩,
  ⟨5401243,5597677⟩,
  ⟨5398514,5595019⟩,
  ⟨5395805,5592380⟩,
  ⟨5393115,5589759⟩,
  ⟨5390443,5587157⟩,
  ⟨5387791,5584573⟩,
  ⟨5385156,5582007⟩,
  ⟨5382539,5579459⟩,
  ⟨5379940,5576928⟩,
  ⟨5377358,5574415⟩,
  ⟨5374794,5571918⟩,
  ⟨5372247,5569438⟩,
  ⟨5369716,5566975⟩,
  ⟨5367202,5564528⟩,
  ⟨5364704,5562097⟩,
  ⟨5362222,5559681⟩,
  ⟨5359756,5557282⟩,
  ⟨5357306,5554898⟩,
  ⟨5354871,5552528⟩,
  ⟨5352452,5550174⟩,
  ⟨5350047,5547835⟩,
  ⟨5347658,5545511⟩,
  ⟨5345283,5543201⟩,
  ⟨5342923,5540905⟩,
  ⟨5340576,5538623⟩,
  ⟨5338244,5536355⟩,
  ⟨5335926,5534101⟩,
  ⟨5333622,5531860⟩,
  ⟨5331332,5529633⟩,
  ⟨5329054,5527419⟩
]

theorem screenA268900Block00128_00160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00128 screenA268900Boundary00160 screenA268900Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00160_00192 : List CellEndpoint := [
  ⟨5326791,5525218⟩,
  ⟨5324540,5523030⟩,
  ⟨5322302,5520854⟩,
  ⟨5320077,5518691⟩,
  ⟨5317865,5516541⟩,
  ⟨5315665,5514403⟩,
  ⟨5313477,5512277⟩,
  ⟨5311302,5510163⟩,
  ⟨5309139,5508061⟩,
  ⟨5306988,5505971⟩,
  ⟨5304848,5503892⟩,
  ⟨5302720,5501825⟩,
  ⟨5300604,5499769⟩,
  ⟨5298499,5497724⟩,
  ⟨5296406,5495690⟩,
  ⟨5294324,5493667⟩,
  ⟨5292252,5491655⟩,
  ⟨5290192,5489654⟩,
  ⟨5288142,5487664⟩,
  ⟨5286103,5485684⟩,
  ⟨5284075,5483714⟩,
  ⟨5282057,5481754⟩,
  ⟨5280049,5479805⟩,
  ⟨5278052,5477865⟩,
  ⟨5276065,5475936⟩,
  ⟨5274088,5474016⟩,
  ⟨5272120,5472107⟩,
  ⟨5270163,5470206⟩,
  ⟨5268215,5468316⟩,
  ⟨5266277,5466434⟩,
  ⟨5264348,5464562⟩,
  ⟨5262429,5462699⟩
]

theorem screenA268900Block00160_00192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00160 screenA268900Boundary00192 screenA268900Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00192_00224 : List CellEndpoint := [
  ⟨5260519,5460846⟩,
  ⟨5258618,5459001⟩,
  ⟨5256727,5457166⟩,
  ⟨5254844,5455339⟩,
  ⟨5252971,5453521⟩,
  ⟨5251106,5451711⟩,
  ⟨5249250,5449911⟩,
  ⟨5247403,5448118⟩,
  ⟨5245564,5446335⟩,
  ⟨5243734,5444559⟩,
  ⟨5241912,5442792⟩,
  ⟨5240099,5441033⟩,
  ⟨5238294,5439282⟩,
  ⟨5236497,5437539⟩,
  ⟨5234708,5435805⟩,
  ⟨5232928,5434078⟩,
  ⟨5231155,5432358⟩,
  ⟨5229390,5430647⟩,
  ⟨5227633,5428943⟩,
  ⟨5225884,5427247⟩,
  ⟨5224143,5425558⟩,
  ⟨5222409,5423877⟩,
  ⟨5220683,5422203⟩,
  ⟨5218964,5420537⟩,
  ⟨5217252,5418878⟩,
  ⟨5215548,5417226⟩,
  ⟨5213851,5415581⟩,
  ⟨5212162,5413943⟩,
  ⟨5210479,5412312⟩,
  ⟨5208804,5410688⟩,
  ⟨5207136,5409071⟩,
  ⟨5205474,5407461⟩
]

theorem screenA268900Block00192_00224 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00192 screenA268900Boundary00224 screenA268900Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00224_00256 : List CellEndpoint := [
  ⟨5203820,5405857⟩,
  ⟨5202172,5404260⟩,
  ⟨5200531,5402670⟩,
  ⟨5198897,5401087⟩,
  ⟨5197270,5399510⟩,
  ⟨5195649,5397939⟩,
  ⟨5194035,5396375⟩,
  ⟨5192427,5394817⟩,
  ⟨5190826,5393266⟩,
  ⟨5189231,5391720⟩,
  ⟨5187642,5390181⟩,
  ⟨5186060,5388649⟩,
  ⟨5184484,5387122⟩,
  ⟨5182914,5385601⟩,
  ⟨5181351,5384086⟩,
  ⟨5179793,5382578⟩,
  ⟨5178242,5381075⟩,
  ⟨5176696,5379578⟩,
  ⟨5175156,5378087⟩,
  ⟨5173623,5376601⟩,
  ⟨5172095,5375121⟩,
  ⟨5170573,5373647⟩,
  ⟨5169057,5372179⟩,
  ⟨5167546,5370716⟩,
  ⟨5166041,5369259⟩,
  ⟨5164542,5367807⟩,
  ⟨5163048,5366361⟩,
  ⟨5161560,5364920⟩,
  ⟨5160077,5363484⟩,
  ⟨5158600,5362054⟩,
  ⟨5157128,5360629⟩,
  ⟨5155662,5359209⟩
]

theorem screenA268900Block00224_00256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00224 screenA268900Boundary00256 screenA268900Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00000_00064 : List CellEndpoint := screenA268900Rows00000_00032++screenA268900Rows00032_00064
theorem screenA268900Block00000_00064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00000 screenA268900Boundary00064 screenA268900Rows00000_00064 :=
  screenA268900Block00000_00032.append screenA268900Block00032_00064

def screenA268900Rows00064_00128 : List CellEndpoint := screenA268900Rows00064_00096++screenA268900Rows00096_00128
theorem screenA268900Block00064_00128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00064 screenA268900Boundary00128 screenA268900Rows00064_00128 :=
  screenA268900Block00064_00096.append screenA268900Block00096_00128

def screenA268900Rows00000_00128 : List CellEndpoint := screenA268900Rows00000_00064++screenA268900Rows00064_00128
theorem screenA268900Block00000_00128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00000 screenA268900Boundary00128 screenA268900Rows00000_00128 :=
  screenA268900Block00000_00064.append screenA268900Block00064_00128

def screenA268900Rows00128_00192 : List CellEndpoint := screenA268900Rows00128_00160++screenA268900Rows00160_00192
theorem screenA268900Block00128_00192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00128 screenA268900Boundary00192 screenA268900Rows00128_00192 :=
  screenA268900Block00128_00160.append screenA268900Block00160_00192

def screenA268900Rows00192_00256 : List CellEndpoint := screenA268900Rows00192_00224++screenA268900Rows00224_00256
theorem screenA268900Block00192_00256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00192 screenA268900Boundary00256 screenA268900Rows00192_00256 :=
  screenA268900Block00192_00224.append screenA268900Block00224_00256

def screenA268900Rows00128_00256 : List CellEndpoint := screenA268900Rows00128_00192++screenA268900Rows00192_00256
theorem screenA268900Block00128_00256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00128 screenA268900Boundary00256 screenA268900Rows00128_00256 :=
  screenA268900Block00128_00192.append screenA268900Block00192_00256

def screenA268900Rows00000_00256 : List CellEndpoint := screenA268900Rows00000_00128++screenA268900Rows00128_00256
theorem screenA268900Block00000_00256 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00000 screenA268900Boundary00256 screenA268900Rows00000_00256 :=
  screenA268900Block00000_00128.append screenA268900Block00128_00256

end V8.RealModel.ScreenGrid
