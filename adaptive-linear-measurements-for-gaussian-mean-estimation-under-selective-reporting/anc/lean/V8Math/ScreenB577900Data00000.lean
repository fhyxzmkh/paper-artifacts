import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows00000_00032 : List CellEndpoint := [
  ⟨7056119,8000000⟩,
  ⟨6860777,7207303⟩,
  ⟨6743989,7016016⟩,
  ⟨6659935,6901755⟩,
  ⟨6594030,6819570⟩,
  ⟨6539710,6755160⟩,
  ⟨6493443,6702093⟩,
  ⟨6453108,6656908⟩,
  ⟨6417329,6617528⟩,
  ⟨6385161,6582605⟩,
  ⟨6355927,6551215⟩,
  ⟨6329126,6522693⟩,
  ⟨6304376,6496551⟩,
  ⟨6281377,6472413⟩,
  ⟨6259894,6449988⟩,
  ⟨6239734,6429043⟩,
  ⟨6220739,6409391⟩,
  ⟨6202780,6390879⟩,
  ⟨6185746,6373377⟩,
  ⟨6169545,6356780⟩,
  ⟨6154096,6340996⟩,
  ⟨6139332,6325948⟩,
  ⟨6125193,6311567⟩,
  ⟨6111626,6297797⟩,
  ⟨6098586,6284586⟩,
  ⟨6086032,6271889⟩,
  ⟨6073930,6259667⟩,
  ⟨6062245,6247885⟩,
  ⟨6050950,6236511⟩,
  ⟨6040019,6225518⟩,
  ⟨6029429,6214880⟩,
  ⟨6019158,6204574⟩
]

theorem screenB577900Block00000_00032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary00032 screenB577900Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 0 screenB577900Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00032_00064 : List CellEndpoint := [
  ⟨6009187,6194580⟩,
  ⟨5999499,6184878⟩,
  ⟨5990077,6175453⟩,
  ⟨5980908,6166287⟩,
  ⟨5971976,6157368⟩,
  ⟨5963271,6148680⟩,
  ⟨5954780,6140214⟩,
  ⟨5946493,6131956⟩,
  ⟨5938400,6123897⟩,
  ⟨5930492,6116028⟩,
  ⟨5922761,6108339⟩,
  ⟨5915198,6100822⟩,
  ⟨5907796,6093469⟩,
  ⟨5900548,6086274⟩,
  ⟨5893448,6079228⟩,
  ⟨5886490,6072327⟩,
  ⟨5879667,6065564⟩,
  ⟨5872975,6058933⟩,
  ⟨5866408,6052429⟩,
  ⟨5859963,6046048⟩,
  ⟨5853633,6039785⟩,
  ⟨5847415,6033634⟩,
  ⟨5841306,6027593⟩,
  ⟨5835300,6021657⟩,
  ⟨5829396,6015823⟩,
  ⟨5823588,6010087⟩,
  ⟨5817874,6004445⟩,
  ⟨5812251,5998895⟩,
  ⟨5806716,5993434⟩,
  ⟨5801266,5988058⟩,
  ⟨5795899,5982765⟩,
  ⟨5790612,5977552⟩
]

theorem screenB577900Block00032_00064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00032 screenB577900Boundary00064 screenB577900Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 32 screenB577900Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00064_00096 : List CellEndpoint := [
  ⟨5785402,5972418⟩,
  ⟨5780267,5967359⟩,
  ⟨5775205,5962373⟩,
  ⟨5770214,5957458⟩,
  ⟨5765292,5952612⟩,
  ⟨5760437,5947833⟩,
  ⟨5755647,5943120⟩,
  ⟨5750920,5938469⟩,
  ⟨5746255,5933881⟩,
  ⟨5741650,5929352⟩,
  ⟨5737103,5924882⟩,
  ⟨5732613,5920469⟩,
  ⟨5728179,5916111⟩,
  ⟨5723798,5911807⟩,
  ⟨5719470,5907556⟩,
  ⟨5715194,5903356⟩,
  ⟨5710968,5899206⟩,
  ⟨5706790,5895105⟩,
  ⟨5702661,5891052⟩,
  ⟨5698578,5887045⟩,
  ⟨5694541,5883083⟩,
  ⟨5690548,5879166⟩,
  ⟨5686599,5875292⟩,
  ⟨5682692,5871461⟩,
  ⟨5678827,5867671⟩,
  ⟨5675003,5863922⟩,
  ⟨5671219,5860212⟩,
  ⟨5667474,5856542⟩,
  ⟨5663767,5852909⟩,
  ⟨5660097,5849313⟩,
  ⟨5656464,5845754⟩,
  ⟨5652867,5842230⟩
]

theorem screenB577900Block00064_00096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00064 screenB577900Boundary00096 screenB577900Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 64 screenB577900Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00096_00128 : List CellEndpoint := [
  ⟨5649304,5838741⟩,
  ⟨5645777,5835287⟩,
  ⟨5642283,5831866⟩,
  ⟨5638822,5828477⟩,
  ⟨5635394,5825121⟩,
  ⟨5631997,5821797⟩,
  ⟨5628632,5818504⟩,
  ⟨5625297,5815241⟩,
  ⟨5621993,5812008⟩,
  ⟨5618718,5808804⟩,
  ⟨5615472,5805628⟩,
  ⟨5612254,5802481⟩,
  ⟨5609065,5799362⟩,
  ⟨5605902,5796270⟩,
  ⟨5602767,5793204⟩,
  ⟨5599658,5790165⟩,
  ⟨5596575,5787152⟩,
  ⟨5593518,5784163⟩,
  ⟨5590486,5781200⟩,
  ⟨5587479,5778261⟩,
  ⟨5584496,5775347⟩,
  ⟨5581537,5772455⟩,
  ⟨5578601,5769588⟩,
  ⟨5575689,5766743⟩,
  ⟨5572799,5763920⟩,
  ⟨5569931,5761120⟩,
  ⟨5567086,5758341⟩,
  ⟨5564262,5755584⟩,
  ⟨5561460,5752848⟩,
  ⟨5558679,5750132⟩,
  ⟨5555918,5747438⟩,
  ⟨5553178,5744763⟩
]

theorem screenB577900Block00096_00128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00096 screenB577900Boundary00128 screenB577900Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 96 screenB577900Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00128_00160 : List CellEndpoint := [
  ⟨5550458,5742108⟩,
  ⟨5547757,5739472⟩,
  ⟨5545076,5736856⟩,
  ⟨5542415,5734259⟩,
  ⟨5539772,5731680⟩,
  ⟨5537148,5729120⟩,
  ⟨5534542,5726578⟩,
  ⟨5531954,5724053⟩,
  ⟨5529384,5721547⟩,
  ⟨5526831,5719057⟩,
  ⟨5524296,5716585⟩,
  ⟨5521778,5714129⟩,
  ⟨5519277,5711691⟩,
  ⟨5516793,5709268⟩,
  ⟨5514325,5706862⟩,
  ⟨5511873,5704471⟩,
  ⟨5509437,5702097⟩,
  ⟨5507016,5699738⟩,
  ⟨5504612,5697394⟩,
  ⟨5502222,5695065⟩,
  ⟨5499848,5692751⟩,
  ⟨5497488,5690452⟩,
  ⟨5495144,5688167⟩,
  ⟨5492814,5685897⟩,
  ⟨5490498,5683641⟩,
  ⟨5488196,5681399⟩,
  ⟨5485909,5679170⟩,
  ⟨5483635,5676955⟩,
  ⟨5481375,5674754⟩,
  ⟨5479128,5672566⟩,
  ⟨5476895,5670391⟩,
  ⟨5474675,5668229⟩
]

theorem screenB577900Block00128_00160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00128 screenB577900Boundary00160 screenB577900Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 128 screenB577900Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00160_00192 : List CellEndpoint := [
  ⟨5472468,5666079⟩,
  ⟨5470273,5663943⟩,
  ⟨5468092,5661818⟩,
  ⟨5465922,5659706⟩,
  ⟨5463766,5657607⟩,
  ⟨5461621,5655519⟩,
  ⟨5459489,5653443⟩,
  ⟨5457368,5651379⟩,
  ⟨5455260,5649327⟩,
  ⟨5453163,5647286⟩,
  ⟨5451077,5645256⟩,
  ⟨5449003,5643238⟩,
  ⟨5446941,5641231⟩,
  ⟨5444889,5639234⟩,
  ⟨5442848,5637249⟩,
  ⟨5440819,5635274⟩,
  ⟨5438800,5633310⟩,
  ⟨5436792,5631356⟩,
  ⟨5434794,5629413⟩,
  ⟨5432807,5627480⟩,
  ⟨5430830,5625557⟩,
  ⟨5428864,5623644⟩,
  ⟨5426907,5621741⟩,
  ⟨5424961,5619848⟩,
  ⟨5423024,5617965⟩,
  ⟨5421097,5616091⟩,
  ⟨5419180,5614227⟩,
  ⟨5417273,5612372⟩,
  ⟨5415375,5610526⟩,
  ⟨5413486,5608690⟩,
  ⟨5411607,5606863⟩,
  ⟨5409737,5605045⟩
]

theorem screenB577900Block00160_00192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00160 screenB577900Boundary00192 screenB577900Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 160 screenB577900Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00192_00224 : List CellEndpoint := [
  ⟨5407876,5603236⟩,
  ⟨5406024,5601435⟩,
  ⟨5404181,5599644⟩,
  ⟨5402346,5597861⟩,
  ⟨5400521,5596087⟩,
  ⟨5398704,5594321⟩,
  ⟨5396896,5592563⟩,
  ⟨5395096,5590814⟩,
  ⟨5393305,5589073⟩,
  ⟨5391522,5587341⟩,
  ⟨5389747,5585616⟩,
  ⟨5387981,5583900⟩,
  ⟨5386222,5582191⟩,
  ⟨5384472,5580491⟩,
  ⟨5382729,5578798⟩,
  ⟨5380995,5577112⟩,
  ⟨5379268,5575435⟩,
  ⟨5377549,5573765⟩,
  ⟨5375837,5572102⟩,
  ⟨5374134,5570447⟩,
  ⟨5372437,5568800⟩,
  ⟨5370748,5567159⟩,
  ⟨5369067,5565526⟩,
  ⟨5367393,5563900⟩,
  ⟨5365726,5562281⟩,
  ⟨5364066,5560669⟩,
  ⟨5362413,5559064⟩,
  ⟨5360768,5557466⟩,
  ⟨5359129,5555875⟩,
  ⟨5357497,5554291⟩,
  ⟨5355872,5552713⟩,
  ⟨5354254,5551142⟩
]

theorem screenB577900Block00192_00224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00192 screenB577900Boundary00224 screenB577900Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 192 screenB577900Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00224_00256 : List CellEndpoint := [
  ⟨5352643,5549578⟩,
  ⟨5351039,5548020⟩,
  ⟨5349441,5546469⟩,
  ⟨5347849,5544924⟩,
  ⟨5346265,5543386⟩,
  ⟨5344686,5541854⟩,
  ⟨5343114,5540328⟩,
  ⟨5341549,5538808⟩,
  ⟨5339989,5537295⟩,
  ⟨5338436,5535787⟩,
  ⟨5336889,5534286⟩,
  ⟨5335349,5532791⟩,
  ⟨5333814,5531302⟩,
  ⟨5332286,5529818⟩,
  ⟨5330763,5528341⟩,
  ⟨5329247,5526869⟩,
  ⟨5327736,5525403⟩,
  ⟨5326231,5523943⟩,
  ⟨5324732,5522489⟩,
  ⟨5323239,5521040⟩,
  ⟨5321751,5519597⟩,
  ⟨5320269,5518159⟩,
  ⟨5318793,5516727⟩,
  ⟨5317322,5515300⟩,
  ⟨5315857,5513879⟩,
  ⟨5314398,5512463⟩,
  ⟨5312944,5511052⟩,
  ⟨5311495,5509647⟩,
  ⟨5310051,5508247⟩,
  ⟨5308613,5506852⟩,
  ⟨5307181,5505463⟩,
  ⟨5305753,5504078⟩
]

theorem screenB577900Block00224_00256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00224 screenB577900Boundary00256 screenB577900Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 224 screenB577900Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00256_00288 : List CellEndpoint := [
  ⟨5304331,5502699⟩,
  ⟨5302913,5501324⟩,
  ⟨5301501,5499955⟩,
  ⟨5300095,5498591⟩,
  ⟨5298693,5497231⟩,
  ⟨5297296,5495877⟩,
  ⟨5295904,5494527⟩,
  ⟨5294517,5493182⟩,
  ⟨5293135,5491842⟩,
  ⟨5291758,5490507⟩,
  ⟨5290385,5489176⟩,
  ⟨5289018,5487851⟩,
  ⟨5287655,5486529⟩,
  ⟨5286297,5485213⟩,
  ⟨5284944,5483901⟩,
  ⟨5283595,5482593⟩,
  ⟨5282251,5481290⟩,
  ⟨5280911,5479992⟩,
  ⟨5279576,5478698⟩,
  ⟨5278246,5477408⟩,
  ⟨5276920,5476123⟩,
  ⟨5275599,5474843⟩,
  ⟨5274282,5473566⟩,
  ⟨5272969,5472294⟩,
  ⟨5271661,5471026⟩,
  ⟨5270357,5469762⟩,
  ⟨5269057,5468503⟩,
  ⟨5267762,5467248⟩,
  ⟨5266471,5465997⟩,
  ⟨5265184,5464750⟩,
  ⟨5263902,5463507⟩,
  ⟨5262623,5462268⟩
]

theorem screenB577900Block00256_00288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00256 screenB577900Boundary00288 screenB577900Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 256 screenB577900Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00288_00320 : List CellEndpoint := [
  ⟨5261349,5461034⟩,
  ⟨5260079,5459803⟩,
  ⟨5258813,5458576⟩,
  ⟨5257551,5457353⟩,
  ⟨5256293,5456135⟩,
  ⟨5255039,5454920⟩,
  ⟨5253789,5453709⟩,
  ⟨5252543,5452502⟩,
  ⟨5251301,5451298⟩,
  ⟨5250063,5450099⟩,
  ⟨5248828,5448903⟩,
  ⟨5247598,5447711⟩,
  ⟨5246371,5446523⟩,
  ⟨5245148,5445338⟩,
  ⟨5243929,5444158⟩,
  ⟨5242714,5442980⟩,
  ⟨5241502,5441807⟩,
  ⟨5240294,5440637⟩,
  ⟨5239090,5439471⟩,
  ⟨5237889,5438308⟩,
  ⟨5236692,5437149⟩,
  ⟨5235499,5435993⟩,
  ⟨5234309,5434841⟩,
  ⟨5233123,5433692⟩,
  ⟨5231941,5432547⟩,
  ⟨5230762,5431405⟩,
  ⟨5229586,5430267⟩,
  ⟨5228414,5429132⟩,
  ⟨5227245,5428000⟩,
  ⟨5226080,5426872⟩,
  ⟨5224918,5425747⟩,
  ⟨5223760,5424626⟩
]

theorem screenB577900Block00288_00320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00288 screenB577900Boundary00320 screenB577900Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 288 screenB577900Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00320_00352 : List CellEndpoint := [
  ⟨5222605,5423507⟩,
  ⟨5221453,5422392⟩,
  ⟨5220305,5421281⟩,
  ⟨5219160,5420172⟩,
  ⟨5218018,5419067⟩,
  ⟨5216879,5417965⟩,
  ⟨5215744,5416866⟩,
  ⟨5214612,5415770⟩,
  ⟨5213483,5414677⟩,
  ⟨5212358,5413588⟩,
  ⟨5211236,5412501⟩,
  ⟨5210116,5411418⟩,
  ⟨5209000,5410338⟩,
  ⟨5207887,5409260⟩,
  ⟨5206777,5408186⟩,
  ⟨5205671,5407115⟩,
  ⟨5204567,5406047⟩,
  ⟨5203466,5404982⟩,
  ⟨5202369,5403919⟩,
  ⟨5201274,5402860⟩,
  ⟨5200183,5401804⟩,
  ⟨5199094,5400750⟩,
  ⟨5198008,5399699⟩,
  ⟨5196926,5398652⟩,
  ⟨5195846,5397607⟩,
  ⟨5194769,5396565⟩,
  ⟨5193695,5395526⟩,
  ⟨5192624,5394489⟩,
  ⟨5191556,5393456⟩,
  ⟨5190490,5392425⟩,
  ⟨5189428,5391397⟩,
  ⟨5188368,5390372⟩
]

theorem screenB577900Block00320_00352 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00320 screenB577900Boundary00352 screenB577900Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 320 screenB577900Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00352_00384 : List CellEndpoint := [
  ⟨5187311,5389349⟩,
  ⟨5186257,5388329⟩,
  ⟨5185206,5387312⟩,
  ⟨5184157,5386298⟩,
  ⟨5183112,5385286⟩,
  ⟨5182068,5384277⟩,
  ⟨5181028,5383270⟩,
  ⟨5179990,5382266⟩,
  ⟨5178955,5381265⟩,
  ⟨5177923,5380267⟩,
  ⟨5176893,5379271⟩,
  ⟨5175866,5378277⟩,
  ⟨5174842,5377286⟩,
  ⟨5173820,5376298⟩,
  ⟨5172801,5375312⟩,
  ⟨5171784,5374329⟩,
  ⟨5170770,5373348⟩,
  ⟨5169759,5372370⟩,
  ⟨5168750,5371394⟩,
  ⟨5167744,5370421⟩,
  ⟨5166740,5369450⟩,
  ⟨5165738,5368481⟩,
  ⟨5164740,5367515⟩,
  ⟨5163743,5366552⟩,
  ⟨5162749,5365590⟩,
  ⟨5161758,5364632⟩,
  ⟨5160769,5363675⟩,
  ⟨5159782,5362721⟩,
  ⟨5158798,5361769⟩,
  ⟨5157816,5360820⟩,
  ⟨5156837,5359873⟩,
  ⟨5155860,5358928⟩
]

theorem screenB577900Block00352_00384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00352 screenB577900Boundary00384 screenB577900Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 352 screenB577900Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00384_00416 : List CellEndpoint := [
  ⟨5154885,5357986⟩,
  ⟨5153913,5357046⟩,
  ⟨5152943,5356108⟩,
  ⟨5151975,5355173⟩,
  ⟨5151010,5354239⟩,
  ⟨5150047,5353308⟩,
  ⟨5149086,5352379⟩,
  ⟨5148128,5351453⟩,
  ⟨5147172,5350528⟩,
  ⟨5146218,5349606⟩,
  ⟨5145266,5348686⟩,
  ⟨5144317,5347769⟩,
  ⟨5143370,5346853⟩,
  ⟨5142425,5345940⟩,
  ⟨5141482,5345028⟩,
  ⟨5140542,5344119⟩,
  ⟨5139604,5343212⟩,
  ⟨5138667,5342307⟩,
  ⟨5137734,5341405⟩,
  ⟨5136802,5340504⟩,
  ⟨5135872,5339605⟩,
  ⟨5134945,5338709⟩,
  ⟨5134019,5337814⟩,
  ⟨5133096,5336922⟩,
  ⟨5132175,5336032⟩,
  ⟨5131256,5335143⟩,
  ⟨5130339,5334257⟩,
  ⟨5129424,5333373⟩,
  ⟨5128511,5332491⟩,
  ⟨5127600,5331610⟩,
  ⟨5126691,5330732⟩,
  ⟨5125785,5329856⟩
]

theorem screenB577900Block00384_00416 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00384 screenB577900Boundary00416 screenB577900Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 384 screenB577900Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00416_00448 : List CellEndpoint := [
  ⟨5124880,5328982⟩,
  ⟨5123977,5328109⟩,
  ⟨5123077,5327239⟩,
  ⟨5122178,5326371⟩,
  ⟨5121281,5325504⟩,
  ⟨5120386,5324640⟩,
  ⟨5119494,5323777⟩,
  ⟨5118603,5322916⟩,
  ⟨5117714,5322057⟩,
  ⟨5116827,5321201⟩,
  ⟨5115942,5320346⟩,
  ⟨5115059,5319492⟩,
  ⟨5114178,5318641⟩,
  ⟨5113299,5317792⟩,
  ⟨5112422,5316944⟩,
  ⟨5111547,5316098⟩,
  ⟨5110673,5315254⟩,
  ⟨5109801,5314412⟩,
  ⟨5108932,5313572⟩,
  ⟨5108064,5312734⟩,
  ⟨5107198,5311897⟩,
  ⟨5106334,5311062⟩,
  ⟨5105471,5310229⟩,
  ⟨5104611,5309398⟩,
  ⟨5103752,5308568⟩,
  ⟨5102895,5307741⟩,
  ⟨5102040,5306915⟩,
  ⟨5101187,5306090⟩,
  ⟨5100335,5305268⟩,
  ⟨5099485,5304447⟩,
  ⟨5098638,5303628⟩,
  ⟨5097791,5302811⟩
]

theorem screenB577900Block00416_00448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00416 screenB577900Boundary00448 screenB577900Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 416 screenB577900Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00448_00480 : List CellEndpoint := [
  ⟨5096947,5301995⟩,
  ⟨5096104,5301181⟩,
  ⟨5095263,5300369⟩,
  ⟨5094424,5299558⟩,
  ⟨5093586,5298749⟩,
  ⟨5092751,5297942⟩,
  ⟨5091917,5297137⟩,
  ⟨5091084,5296333⟩,
  ⟨5090254,5295530⟩,
  ⟨5089425,5294730⟩,
  ⟨5088597,5293931⟩,
  ⟨5087772,5293134⟩,
  ⟨5086948,5292338⟩,
  ⟨5086125,5291544⟩,
  ⟨5085305,5290751⟩,
  ⟨5084486,5289961⟩,
  ⟨5083668,5289171⟩,
  ⟨5082853,5288384⟩,
  ⟨5082039,5287597⟩,
  ⟨5081226,5286813⟩,
  ⟨5080415,5286030⟩,
  ⟨5079606,5285249⟩,
  ⟨5078798,5284469⟩,
  ⟨5077992,5283690⟩,
  ⟨5077188,5282914⟩,
  ⟨5076385,5282138⟩,
  ⟨5075584,5281365⟩,
  ⟨5074784,5280593⟩,
  ⟨5073986,5279822⟩,
  ⟨5073189,5279053⟩,
  ⟨5072394,5278285⟩,
  ⟨5071600,5277519⟩
]

theorem screenB577900Block00448_00480 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00448 screenB577900Boundary00480 screenB577900Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 448 screenB577900Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00480_00512 : List CellEndpoint := [
  ⟨5070808,5276755⟩,
  ⟨5070018,5275991⟩,
  ⟨5069229,5275230⟩,
  ⟨5068442,5274470⟩,
  ⟨5067656,5273711⟩,
  ⟨5066871,5272954⟩,
  ⟨5066088,5272198⟩,
  ⟨5065307,5271443⟩,
  ⟨5064527,5270691⟩,
  ⟨5063748,5269939⟩,
  ⟨5062971,5269189⟩,
  ⟨5062196,5268441⟩,
  ⟨5061422,5267693⟩,
  ⟨5060649,5266948⟩,
  ⟨5059878,5266203⟩,
  ⟨5059108,5265460⟩,
  ⟨5058340,5264719⟩,
  ⟨5057573,5263979⟩,
  ⟨5056808,5263240⟩,
  ⟨5056044,5262503⟩,
  ⟨5055282,5261767⟩,
  ⟨5054520,5261032⟩,
  ⟨5053761,5260299⟩,
  ⟨5053002,5259567⟩,
  ⟨5052245,5258836⟩,
  ⟨5051490,5258107⟩,
  ⟨5050736,5257379⟩,
  ⟨5049983,5256653⟩,
  ⟨5049232,5255928⟩,
  ⟨5048482,5255204⟩,
  ⟨5047733,5254482⟩,
  ⟨5046986,5253760⟩
]

theorem screenB577900Block00480_00512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00480 screenB577900Boundary00512 screenB577900Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 480 screenB577900Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00512_00544 : List CellEndpoint := [
  ⟨5046240,5253041⟩,
  ⟨5045495,5252322⟩,
  ⟨5044752,5251605⟩,
  ⟨5044010,5250889⟩,
  ⟨5043269,5250174⟩,
  ⟨5042530,5249461⟩,
  ⟨5041792,5248749⟩,
  ⟨5041056,5248038⟩,
  ⟨5040320,5247329⟩,
  ⟨5039586,5246621⟩,
  ⟨5038854,5245914⟩,
  ⟨5038122,5245208⟩,
  ⟨5037392,5244504⟩,
  ⟨5036664,5243801⟩,
  ⟨5035936,5243099⟩,
  ⟨5035210,5242398⟩,
  ⟨5034485,5241699⟩,
  ⟨5033761,5241000⟩,
  ⟨5033039,5240303⟩,
  ⟨5032318,5239608⟩,
  ⟨5031598,5238913⟩,
  ⟨5030879,5238220⟩,
  ⟨5030162,5237528⟩,
  ⟨5029446,5236837⟩,
  ⟨5028731,5236147⟩,
  ⟨5028017,5235459⟩,
  ⟨5027305,5234772⟩,
  ⟨5026594,5234086⟩,
  ⟨5025884,5233401⟩,
  ⟨5025175,5232717⟩,
  ⟨5024467,5232035⟩,
  ⟨5023761,5231353⟩
]

theorem screenB577900Block00512_00544 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00512 screenB577900Boundary00544 screenB577900Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 512 screenB577900Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00544_00576 : List CellEndpoint := [
  ⟨5023056,5230673⟩,
  ⟨5022352,5229994⟩,
  ⟨5021649,5229316⟩,
  ⟨5020948,5228640⟩,
  ⟨5020247,5227964⟩,
  ⟨5019548,5227290⟩,
  ⟨5018850,5226616⟩,
  ⟨5018153,5225944⟩,
  ⟨5017458,5225273⟩,
  ⟨5016763,5224604⟩,
  ⟨5016070,5223935⟩,
  ⟨5015378,5223267⟩,
  ⟨5014687,5222601⟩,
  ⟨5013997,5221936⟩,
  ⟨5013308,5221271⟩,
  ⟨5012621,5220608⟩,
  ⟨5011934,5219946⟩,
  ⟨5011249,5219285⟩,
  ⟨5010565,5218626⟩,
  ⟨5009882,5217967⟩,
  ⟨5009200,5217309⟩,
  ⟨5008519,5216653⟩,
  ⟨5007840,5215997⟩,
  ⟨5007161,5215343⟩,
  ⟨5006484,5214690⟩,
  ⟨5005807,5214038⟩,
  ⟨5005132,5213386⟩,
  ⟨5004458,5212736⟩,
  ⟨5003785,5212087⟩,
  ⟨5003113,5211439⟩,
  ⟨5002442,5210793⟩,
  ⟨5001772,5210147⟩
]

theorem screenB577900Block00544_00576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00544 screenB577900Boundary00576 screenB577900Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 544 screenB577900Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00576_00608 : List CellEndpoint := [
  ⟨5001104,5209502⟩,
  ⟨5000436,5208858⟩,
  ⟨4999769,5208215⟩,
  ⟨4999104,5207574⟩,
  ⟨4998439,5206933⟩,
  ⟨4997776,5206294⟩,
  ⟨4997114,5205655⟩,
  ⟨4996452,5205017⟩,
  ⟨4995792,5204381⟩,
  ⟨4995133,5203745⟩,
  ⟨4994475,5203111⟩,
  ⟨4993818,5202477⟩,
  ⟨4993162,5201845⟩,
  ⟨4992507,5201213⟩,
  ⟨4991853,5200583⟩,
  ⟨4991200,5199953⟩,
  ⟨4990548,5199325⟩,
  ⟨4989897,5198697⟩,
  ⟨4989247,5198071⟩,
  ⟨4988598,5197445⟩,
  ⟨4987950,5196821⟩,
  ⟨4987303,5196197⟩,
  ⟨4986658,5195574⟩,
  ⟨4986013,5194953⟩,
  ⟨4985369,5194332⟩,
  ⟨4984726,5193712⟩,
  ⟨4984084,5193094⟩,
  ⟨4983443,5192476⟩,
  ⟨4982803,5191859⟩,
  ⟨4982164,5191243⟩,
  ⟨4981526,5190628⟩,
  ⟨4980889,5190014⟩
]

theorem screenB577900Block00576_00608 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00576 screenB577900Boundary00608 screenB577900Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 576 screenB577900Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00608_00640 : List CellEndpoint := [
  ⟨4980253,5189401⟩,
  ⟨4979618,5188789⟩,
  ⟨4978984,5188178⟩,
  ⟨4978351,5187568⟩,
  ⟨4977719,5186958⟩,
  ⟨4977088,5186350⟩,
  ⟨4976457,5185743⟩,
  ⟨4975828,5185136⟩,
  ⟨4975200,5184530⟩,
  ⟨4974572,5183926⟩,
  ⟨4973946,5183322⟩,
  ⟨4973320,5182719⟩,
  ⟨4972696,5182117⟩,
  ⟨4972072,5181516⟩,
  ⟨4971449,5180916⟩,
  ⟨4970827,5180317⟩,
  ⟨4970207,5179718⟩,
  ⟨4969587,5179121⟩,
  ⟨4968968,5178524⟩,
  ⟨4968349,5177929⟩,
  ⟨4967732,5177334⟩,
  ⟨4967116,5176740⟩,
  ⟨4966500,5176147⟩,
  ⟨4965886,5175555⟩,
  ⟨4965272,5174963⟩,
  ⟨4964660,5174373⟩,
  ⟨4964048,5173783⟩,
  ⟨4963437,5173195⟩,
  ⟨4962827,5172607⟩,
  ⟨4962218,5172020⟩,
  ⟨4961609,5171434⟩,
  ⟨4961002,5170849⟩
]

theorem screenB577900Block00608_00640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00608 screenB577900Boundary00640 screenB577900Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 608 screenB577900Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00640_00672 : List CellEndpoint := [
  ⟨4960396,5170264⟩,
  ⟨4959790,5169681⟩,
  ⟨4959185,5169098⟩,
  ⟨4958581,5168516⟩,
  ⟨4957978,5167935⟩,
  ⟨4957376,5167355⟩,
  ⟨4956775,5166776⟩,
  ⟨4956174,5166197⟩,
  ⟨4955575,5165619⟩,
  ⟨4954976,5165043⟩,
  ⟨4954378,5164467⟩,
  ⟨4953781,5163891⟩,
  ⟨4953185,5163317⟩,
  ⟨4952590,5162744⟩,
  ⟨4951995,5162171⟩,
  ⟨4951402,5161599⟩,
  ⟨4950809,5161028⟩,
  ⟨4950217,5160458⟩,
  ⟨4949626,5159888⟩,
  ⟨4949036,5159319⟩,
  ⟨4948446,5158752⟩,
  ⟨4947858,5158185⟩,
  ⟨4947270,5157618⟩,
  ⟨4946683,5157053⟩,
  ⟨4946097,5156488⟩,
  ⟨4945511,5155924⟩,
  ⟨4944927,5155361⟩,
  ⟨4944343,5154799⟩,
  ⟨4943760,5154237⟩,
  ⟨4943178,5153677⟩,
  ⟨4942597,5153117⟩,
  ⟨4942016,5152558⟩
]

theorem screenB577900Block00640_00672 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00640 screenB577900Boundary00672 screenB577900Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 640 screenB577900Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00672_00704 : List CellEndpoint := [
  ⟨4941436,5151999⟩,
  ⟨4940857,5151442⟩,
  ⟨4940279,5150885⟩,
  ⟨4939702,5150329⟩,
  ⟨4939126,5149773⟩,
  ⟨4938550,5149219⟩,
  ⟨4937975,5148665⟩,
  ⟨4937401,5148112⟩,
  ⟨4936827,5147560⟩,
  ⟨4936255,5147008⟩,
  ⟨4935683,5146458⟩,
  ⟨4935112,5145908⟩,
  ⟨4934541,5145358⟩,
  ⟨4933972,5144810⟩,
  ⟨4933403,5144262⟩,
  ⟨4932835,5143715⟩,
  ⟨4932268,5143169⟩,
  ⟨4931702,5142623⟩,
  ⟨4931136,5142078⟩,
  ⟨4930571,5141534⟩,
  ⟨4930007,5140991⟩,
  ⟨4929443,5140448⟩,
  ⟨4928881,5139907⟩,
  ⟨4928319,5139365⟩,
  ⟨4927758,5138825⟩,
  ⟨4927197,5138285⟩,
  ⟨4926637,5137746⟩,
  ⟨4926079,5137208⟩,
  ⟨4925520,5136671⟩,
  ⟨4924963,5136134⟩,
  ⟨4924406,5135598⟩,
  ⟨4923850,5135062⟩
]

theorem screenB577900Block00672_00704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00672 screenB577900Boundary00704 screenB577900Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 672 screenB577900Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00704_00736 : List CellEndpoint := [
  ⟨4923295,5134528⟩,
  ⟨4922740,5133994⟩,
  ⟨4922186,5133460⟩,
  ⟨4921633,5132928⟩,
  ⟨4921081,5132396⟩,
  ⟨4920529,5131865⟩,
  ⟨4919978,5131334⟩,
  ⟨4919428,5130804⟩,
  ⟨4918879,5130275⟩,
  ⟨4918330,5129747⟩,
  ⟨4917782,5129219⟩,
  ⟨4917234,5128692⟩,
  ⟨4916688,5128166⟩,
  ⟨4916142,5127640⟩,
  ⟨4915597,5127115⟩,
  ⟨4915052,5126591⟩,
  ⟨4914508,5126067⟩,
  ⟨4913965,5125544⟩,
  ⟨4913423,5125022⟩,
  ⟨4912881,5124501⟩,
  ⟨4912340,5123980⟩,
  ⟨4911799,5123459⟩,
  ⟨4911260,5122940⟩,
  ⟨4910721,5122421⟩,
  ⟨4910182,5121903⟩,
  ⟨4909645,5121385⟩,
  ⟨4909108,5120868⟩,
  ⟨4908572,5120352⟩,
  ⟨4908036,5119836⟩,
  ⟨4907501,5119321⟩,
  ⟨4906967,5118807⟩,
  ⟨4906433,5118294⟩
]

theorem screenB577900Block00704_00736 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00704 screenB577900Boundary00736 screenB577900Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 704 screenB577900Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00736_00768 : List CellEndpoint := [
  ⟨4905900,5117781⟩,
  ⟨4905368,5117268⟩,
  ⟨4904837,5116757⟩,
  ⟨4904306,5116245⟩,
  ⟨4903775,5115735⟩,
  ⟨4903246,5115225⟩,
  ⟨4902717,5114716⟩,
  ⟨4902189,5114208⟩,
  ⟨4901661,5113700⟩,
  ⟨4901134,5113193⟩,
  ⟨4900608,5112686⟩,
  ⟨4900082,5112180⟩,
  ⟨4899557,5111675⟩,
  ⟨4899033,5111170⟩,
  ⟨4898509,5110666⟩,
  ⟨4897986,5110163⟩,
  ⟨4897464,5109660⟩,
  ⟨4896942,5109158⟩,
  ⟨4896421,5108656⟩,
  ⟨4895900,5108155⟩,
  ⟨4895381,5107655⟩,
  ⟨4894861,5107155⟩,
  ⟨4894343,5106656⟩,
  ⟨4893825,5106157⟩,
  ⟨4893307,5105659⟩,
  ⟨4892791,5105162⟩,
  ⟨4892275,5104666⟩,
  ⟨4891759,5104169⟩,
  ⟨4891244,5103674⟩,
  ⟨4890730,5103179⟩,
  ⟨4890217,5102685⟩,
  ⟨4889704,5102191⟩
]

theorem screenB577900Block00736_00768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00736 screenB577900Boundary00768 screenB577900Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 736 screenB577900Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00768_00800 : List CellEndpoint := [
  ⟨4889191,5101698⟩,
  ⟨4888680,5101206⟩,
  ⟨4888169,5100714⟩,
  ⟨4887658,5100223⟩,
  ⟨4887148,5099732⟩,
  ⟨4886639,5099242⟩,
  ⟨4886130,5098752⟩,
  ⟨4885622,5098263⟩,
  ⟨4885115,5097775⟩,
  ⟨4884608,5097287⟩,
  ⟨4884102,5096800⟩,
  ⟨4883596,5096314⟩,
  ⟨4883091,5095828⟩,
  ⟨4882587,5095342⟩,
  ⟨4882083,5094858⟩,
  ⟨4881579,5094373⟩,
  ⟨4881077,5093890⟩,
  ⟨4880575,5093406⟩,
  ⟨4880073,5092924⟩,
  ⟨4879572,5092442⟩,
  ⟨4879072,5091961⟩,
  ⟨4878572,5091480⟩,
  ⟨4878073,5091000⟩,
  ⟨4877575,5090520⟩,
  ⟨4877077,5090041⟩,
  ⟨4876579,5089562⟩,
  ⟨4876082,5089084⟩,
  ⟨4875586,5088607⟩,
  ⟨4875091,5088130⟩,
  ⟨4874596,5087653⟩,
  ⟨4874101,5087178⟩,
  ⟨4873607,5086703⟩
]

theorem screenB577900Block00768_00800 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00768 screenB577900Boundary00800 screenB577900Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 768 screenB577900Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00800_00832 : List CellEndpoint := [
  ⟨4873114,5086228⟩,
  ⟨4872621,5085754⟩,
  ⟨4872129,5085280⟩,
  ⟨4871637,5084807⟩,
  ⟨4871146,5084335⟩,
  ⟨4870655,5083863⟩,
  ⟨4870165,5083391⟩,
  ⟨4869676,5082921⟩,
  ⟨4869187,5082450⟩,
  ⟨4868699,5081981⟩,
  ⟨4868211,5081511⟩,
  ⟨4867724,5081043⟩,
  ⟨4867237,5080575⟩,
  ⟨4866751,5080107⟩,
  ⟨4866266,5079640⟩,
  ⟨4865781,5079173⟩,
  ⟨4865296,5078707⟩,
  ⟨4864813,5078242⟩,
  ⟨4864329,5077777⟩,
  ⟨4863846,5077313⟩,
  ⟨4863364,5076849⟩,
  ⟨4862883,5076385⟩,
  ⟨4862401,5075922⟩,
  ⟨4861921,5075460⟩,
  ⟨4861441,5074998⟩,
  ⟨4860961,5074537⟩,
  ⟨4860482,5074076⟩,
  ⟨4860004,5073616⟩,
  ⟨4859526,5073156⟩,
  ⟨4859048,5072697⟩,
  ⟨4858571,5072239⟩,
  ⟨4858095,5071780⟩
]

theorem screenB577900Block00800_00832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00800 screenB577900Boundary00832 screenB577900Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 800 screenB577900Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00832_00864 : List CellEndpoint := [
  ⟨4857619,5071323⟩,
  ⟨4857144,5070866⟩,
  ⟨4856669,5070409⟩,
  ⟨4856195,5069953⟩,
  ⟨4855721,5069497⟩,
  ⟨4855248,5069042⟩,
  ⟨4854776,5068588⟩,
  ⟨4854303,5068133⟩,
  ⟨4853832,5067680⟩,
  ⟨4853361,5067227⟩,
  ⟨4852890,5066774⟩,
  ⟨4852420,5066322⟩,
  ⟨4851950,5065871⟩,
  ⟨4851481,5065419⟩,
  ⟨4851013,5064969⟩,
  ⟨4850545,5064519⟩,
  ⟨4850077,5064069⟩,
  ⟨4849610,5063620⟩,
  ⟨4849144,5063171⟩,
  ⟨4848678,5062723⟩,
  ⟨4848212,5062276⟩,
  ⟨4847747,5061828⟩,
  ⟨4847283,5061382⟩,
  ⟨4846819,5060936⟩,
  ⟨4846356,5060490⟩,
  ⟨4845893,5060045⟩,
  ⟨4845430,5059600⟩,
  ⟨4844968,5059156⟩,
  ⟨4844507,5058712⟩,
  ⟨4844046,5058269⟩,
  ⟨4843585,5057826⟩,
  ⟨4843125,5057383⟩
]

theorem screenB577900Block00832_00864 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00832 screenB577900Boundary00864 screenB577900Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 832 screenB577900Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00864_00896 : List CellEndpoint := [
  ⟨4842666,5056942⟩,
  ⟨4842207,5056500⟩,
  ⟨4841748,5056059⟩,
  ⟨4841290,5055619⟩,
  ⟨4840833,5055179⟩,
  ⟨4840375,5054739⟩,
  ⟨4839919,5054300⟩,
  ⟨4839463,5053862⟩,
  ⟨4839007,5053424⟩,
  ⟨4838552,5052986⟩,
  ⟨4838097,5052549⟩,
  ⟨4837643,5052112⟩,
  ⟨4837189,5051676⟩,
  ⟨4836736,5051240⟩,
  ⟨4836284,5050805⟩,
  ⟨4835831,5050370⟩,
  ⟨4835379,5049936⟩,
  ⟨4834928,5049502⟩,
  ⟨4834477,5049068⟩,
  ⟨4834027,5048635⟩,
  ⟨4833577,5048203⟩,
  ⟨4833128,5047771⟩,
  ⟨4832679,5047339⟩,
  ⟨4832230,5046908⟩,
  ⟨4831782,5046477⟩,
  ⟨4831335,5046047⟩,
  ⟨4830887,5045617⟩,
  ⟨4830441,5045187⟩,
  ⟨4829995,5044759⟩,
  ⟨4829549,5044330⟩,
  ⟨4829104,5043902⟩,
  ⟨4828659,5043474⟩
]

theorem screenB577900Block00864_00896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00864 screenB577900Boundary00896 screenB577900Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 864 screenB577900Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00896_00928 : List CellEndpoint := [
  ⟨4828215,5043047⟩,
  ⟨4827771,5042620⟩,
  ⟨4827327,5042194⟩,
  ⟨4826884,5041768⟩,
  ⟨4826442,5041343⟩,
  ⟨4826000,5040918⟩,
  ⟨4825558,5040493⟩,
  ⟨4825117,5040069⟩,
  ⟨4824676,5039646⟩,
  ⟨4824236,5039222⟩,
  ⟨4823796,5038800⟩,
  ⟨4823357,5038377⟩,
  ⟨4822918,5037955⟩,
  ⟨4822479,5037534⟩,
  ⟨4822041,5037113⟩,
  ⟨4821604,5036692⟩,
  ⟨4821167,5036272⟩,
  ⟨4820730,5035852⟩,
  ⟨4820294,5035433⟩,
  ⟨4819858,5035014⟩,
  ⟨4819422,5034596⟩,
  ⟨4818988,5034177⟩,
  ⟨4818553,5033760⟩,
  ⟨4818119,5033343⟩,
  ⟨4817685,5032926⟩,
  ⟨4817252,5032509⟩,
  ⟨4816819,5032093⟩,
  ⟨4816387,5031678⟩,
  ⟨4815955,5031263⟩,
  ⟨4815524,5030848⟩,
  ⟨4815093,5030434⟩,
  ⟨4814662,5030020⟩
]

theorem screenB577900Block00896_00928 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00896 screenB577900Boundary00928 screenB577900Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 896 screenB577900Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00928_00960 : List CellEndpoint := [
  ⟨4814232,5029606⟩,
  ⟨4813802,5029193⟩,
  ⟨4813373,5028781⟩,
  ⟨4812944,5028369⟩,
  ⟨4812515,5027957⟩,
  ⟨4812087,5027545⟩,
  ⟨4811660,5027134⟩,
  ⟨4811232,5026724⟩,
  ⟨4810806,5026314⟩,
  ⟨4810379,5025904⟩,
  ⟨4809953,5025495⟩,
  ⟨4809528,5025086⟩,
  ⟨4809103,5024677⟩,
  ⟨4808678,5024269⟩,
  ⟨4808254,5023861⟩,
  ⟨4807830,5023454⟩,
  ⟨4807406,5023047⟩,
  ⟨4806983,5022640⟩,
  ⟨4806561,5022234⟩,
  ⟨4806139,5021828⟩,
  ⟨4805717,5021423⟩,
  ⟨4805295,5021018⟩,
  ⟨4804874,5020614⟩,
  ⟨4804454,5020209⟩,
  ⟨4804034,5019806⟩,
  ⟨4803614,5019402⟩,
  ⟨4803194,5018999⟩,
  ⟨4802776,5018597⟩,
  ⟨4802357,5018194⟩,
  ⟨4801939,5017793⟩,
  ⟨4801521,5017391⟩,
  ⟨4801104,5016990⟩
]

theorem screenB577900Block00928_00960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00928 screenB577900Boundary00960 screenB577900Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 928 screenB577900Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00960_00992 : List CellEndpoint := [
  ⟨4800687,5016590⟩,
  ⟨4800270,5016189⟩,
  ⟨4799854,5015789⟩,
  ⟨4799438,5015390⟩,
  ⟨4799023,5014991⟩,
  ⟨4798608,5014592⟩,
  ⟨4798194,5014194⟩,
  ⟨4797779,5013796⟩,
  ⟨4797366,5013398⟩,
  ⟨4796952,5013001⟩,
  ⟨4796539,5012604⟩,
  ⟨4796127,5012208⟩,
  ⟨4795715,5011812⟩,
  ⟨4795303,5011416⟩,
  ⟨4794891,5011021⟩,
  ⟨4794480,5010626⟩,
  ⟨4794070,5010232⟩,
  ⟨4793659,5009837⟩,
  ⟨4793250,5009444⟩,
  ⟨4792840,5009050⟩,
  ⟨4792431,5008657⟩,
  ⟨4792022,5008264⟩,
  ⟨4791614,5007872⟩,
  ⟨4791206,5007480⟩,
  ⟨4790798,5007089⟩,
  ⟨4790391,5006698⟩,
  ⟨4789985,5006307⟩,
  ⟨4789578,5005916⟩,
  ⟨4789172,5005526⟩,
  ⟨4788766,5005136⟩,
  ⟨4788361,5004747⟩,
  ⟨4787956,5004358⟩
]

theorem screenB577900Block00960_00992 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00960 screenB577900Boundary00992 screenB577900Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 960 screenB577900Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00992_01024 : List CellEndpoint := [
  ⟨4787552,5003969⟩,
  ⟨4787148,5003581⟩,
  ⟨4786744,5003193⟩,
  ⟨4786340,5002806⟩,
  ⟨4785937,5002419⟩,
  ⟨4785535,5002032⟩,
  ⟨4785132,5001645⟩,
  ⟨4784731,5001259⟩,
  ⟨4784329,5000874⟩,
  ⟨4783928,5000488⟩,
  ⟨4783527,5000103⟩,
  ⟨4783127,4999718⟩,
  ⟨4782727,4999334⟩,
  ⟨4782327,4998950⟩,
  ⟨4781928,4998567⟩,
  ⟨4781529,4998183⟩,
  ⟨4781130,4997801⟩,
  ⟨4780732,4997418⟩,
  ⟨4780334,4997036⟩,
  ⟨4779936,4996654⟩,
  ⟨4779539,4996272⟩,
  ⟨4779142,4995891⟩,
  ⟨4778746,4995511⟩,
  ⟨4778350,4995130⟩,
  ⟨4777954,4994750⟩,
  ⟨4777559,4994370⟩,
  ⟨4777164,4993991⟩,
  ⟨4776769,4993612⟩,
  ⟨4776375,4993233⟩,
  ⟨4775981,4992855⟩,
  ⟨4775587,4992477⟩,
  ⟨4775194,4992099⟩
]

theorem screenB577900Block00992_01024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00992 screenB577900Boundary01024 screenB577900Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 992 screenB577900Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows00000_00064 : List CellEndpoint := screenB577900Rows00000_00032++screenB577900Rows00032_00064
theorem screenB577900Block00000_00064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary00064 screenB577900Rows00000_00064 :=
  screenB577900Block00000_00032.append screenB577900Block00032_00064

def screenB577900Rows00064_00128 : List CellEndpoint := screenB577900Rows00064_00096++screenB577900Rows00096_00128
theorem screenB577900Block00064_00128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00064 screenB577900Boundary00128 screenB577900Rows00064_00128 :=
  screenB577900Block00064_00096.append screenB577900Block00096_00128

def screenB577900Rows00000_00128 : List CellEndpoint := screenB577900Rows00000_00064++screenB577900Rows00064_00128
theorem screenB577900Block00000_00128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary00128 screenB577900Rows00000_00128 :=
  screenB577900Block00000_00064.append screenB577900Block00064_00128

def screenB577900Rows00128_00192 : List CellEndpoint := screenB577900Rows00128_00160++screenB577900Rows00160_00192
theorem screenB577900Block00128_00192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00128 screenB577900Boundary00192 screenB577900Rows00128_00192 :=
  screenB577900Block00128_00160.append screenB577900Block00160_00192

def screenB577900Rows00192_00256 : List CellEndpoint := screenB577900Rows00192_00224++screenB577900Rows00224_00256
theorem screenB577900Block00192_00256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00192 screenB577900Boundary00256 screenB577900Rows00192_00256 :=
  screenB577900Block00192_00224.append screenB577900Block00224_00256

def screenB577900Rows00128_00256 : List CellEndpoint := screenB577900Rows00128_00192++screenB577900Rows00192_00256
theorem screenB577900Block00128_00256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00128 screenB577900Boundary00256 screenB577900Rows00128_00256 :=
  screenB577900Block00128_00192.append screenB577900Block00192_00256

def screenB577900Rows00000_00256 : List CellEndpoint := screenB577900Rows00000_00128++screenB577900Rows00128_00256
theorem screenB577900Block00000_00256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary00256 screenB577900Rows00000_00256 :=
  screenB577900Block00000_00128.append screenB577900Block00128_00256

def screenB577900Rows00256_00320 : List CellEndpoint := screenB577900Rows00256_00288++screenB577900Rows00288_00320
theorem screenB577900Block00256_00320 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00256 screenB577900Boundary00320 screenB577900Rows00256_00320 :=
  screenB577900Block00256_00288.append screenB577900Block00288_00320

def screenB577900Rows00320_00384 : List CellEndpoint := screenB577900Rows00320_00352++screenB577900Rows00352_00384
theorem screenB577900Block00320_00384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00320 screenB577900Boundary00384 screenB577900Rows00320_00384 :=
  screenB577900Block00320_00352.append screenB577900Block00352_00384

def screenB577900Rows00256_00384 : List CellEndpoint := screenB577900Rows00256_00320++screenB577900Rows00320_00384
theorem screenB577900Block00256_00384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00256 screenB577900Boundary00384 screenB577900Rows00256_00384 :=
  screenB577900Block00256_00320.append screenB577900Block00320_00384

def screenB577900Rows00384_00448 : List CellEndpoint := screenB577900Rows00384_00416++screenB577900Rows00416_00448
theorem screenB577900Block00384_00448 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00384 screenB577900Boundary00448 screenB577900Rows00384_00448 :=
  screenB577900Block00384_00416.append screenB577900Block00416_00448

def screenB577900Rows00448_00512 : List CellEndpoint := screenB577900Rows00448_00480++screenB577900Rows00480_00512
theorem screenB577900Block00448_00512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00448 screenB577900Boundary00512 screenB577900Rows00448_00512 :=
  screenB577900Block00448_00480.append screenB577900Block00480_00512

def screenB577900Rows00384_00512 : List CellEndpoint := screenB577900Rows00384_00448++screenB577900Rows00448_00512
theorem screenB577900Block00384_00512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00384 screenB577900Boundary00512 screenB577900Rows00384_00512 :=
  screenB577900Block00384_00448.append screenB577900Block00448_00512

def screenB577900Rows00256_00512 : List CellEndpoint := screenB577900Rows00256_00384++screenB577900Rows00384_00512
theorem screenB577900Block00256_00512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00256 screenB577900Boundary00512 screenB577900Rows00256_00512 :=
  screenB577900Block00256_00384.append screenB577900Block00384_00512

def screenB577900Rows00000_00512 : List CellEndpoint := screenB577900Rows00000_00256++screenB577900Rows00256_00512
theorem screenB577900Block00000_00512 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary00512 screenB577900Rows00000_00512 :=
  screenB577900Block00000_00256.append screenB577900Block00256_00512

def screenB577900Rows00512_00576 : List CellEndpoint := screenB577900Rows00512_00544++screenB577900Rows00544_00576
theorem screenB577900Block00512_00576 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00512 screenB577900Boundary00576 screenB577900Rows00512_00576 :=
  screenB577900Block00512_00544.append screenB577900Block00544_00576

def screenB577900Rows00576_00640 : List CellEndpoint := screenB577900Rows00576_00608++screenB577900Rows00608_00640
theorem screenB577900Block00576_00640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00576 screenB577900Boundary00640 screenB577900Rows00576_00640 :=
  screenB577900Block00576_00608.append screenB577900Block00608_00640

def screenB577900Rows00512_00640 : List CellEndpoint := screenB577900Rows00512_00576++screenB577900Rows00576_00640
theorem screenB577900Block00512_00640 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00512 screenB577900Boundary00640 screenB577900Rows00512_00640 :=
  screenB577900Block00512_00576.append screenB577900Block00576_00640

def screenB577900Rows00640_00704 : List CellEndpoint := screenB577900Rows00640_00672++screenB577900Rows00672_00704
theorem screenB577900Block00640_00704 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00640 screenB577900Boundary00704 screenB577900Rows00640_00704 :=
  screenB577900Block00640_00672.append screenB577900Block00672_00704

def screenB577900Rows00704_00768 : List CellEndpoint := screenB577900Rows00704_00736++screenB577900Rows00736_00768
theorem screenB577900Block00704_00768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00704 screenB577900Boundary00768 screenB577900Rows00704_00768 :=
  screenB577900Block00704_00736.append screenB577900Block00736_00768

def screenB577900Rows00640_00768 : List CellEndpoint := screenB577900Rows00640_00704++screenB577900Rows00704_00768
theorem screenB577900Block00640_00768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00640 screenB577900Boundary00768 screenB577900Rows00640_00768 :=
  screenB577900Block00640_00704.append screenB577900Block00704_00768

def screenB577900Rows00512_00768 : List CellEndpoint := screenB577900Rows00512_00640++screenB577900Rows00640_00768
theorem screenB577900Block00512_00768 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00512 screenB577900Boundary00768 screenB577900Rows00512_00768 :=
  screenB577900Block00512_00640.append screenB577900Block00640_00768

def screenB577900Rows00768_00832 : List CellEndpoint := screenB577900Rows00768_00800++screenB577900Rows00800_00832
theorem screenB577900Block00768_00832 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00768 screenB577900Boundary00832 screenB577900Rows00768_00832 :=
  screenB577900Block00768_00800.append screenB577900Block00800_00832

def screenB577900Rows00832_00896 : List CellEndpoint := screenB577900Rows00832_00864++screenB577900Rows00864_00896
theorem screenB577900Block00832_00896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00832 screenB577900Boundary00896 screenB577900Rows00832_00896 :=
  screenB577900Block00832_00864.append screenB577900Block00864_00896

def screenB577900Rows00768_00896 : List CellEndpoint := screenB577900Rows00768_00832++screenB577900Rows00832_00896
theorem screenB577900Block00768_00896 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00768 screenB577900Boundary00896 screenB577900Rows00768_00896 :=
  screenB577900Block00768_00832.append screenB577900Block00832_00896

def screenB577900Rows00896_00960 : List CellEndpoint := screenB577900Rows00896_00928++screenB577900Rows00928_00960
theorem screenB577900Block00896_00960 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00896 screenB577900Boundary00960 screenB577900Rows00896_00960 :=
  screenB577900Block00896_00928.append screenB577900Block00928_00960

def screenB577900Rows00960_01024 : List CellEndpoint := screenB577900Rows00960_00992++screenB577900Rows00992_01024
theorem screenB577900Block00960_01024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00960 screenB577900Boundary01024 screenB577900Rows00960_01024 :=
  screenB577900Block00960_00992.append screenB577900Block00992_01024

def screenB577900Rows00896_01024 : List CellEndpoint := screenB577900Rows00896_00960++screenB577900Rows00960_01024
theorem screenB577900Block00896_01024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00896 screenB577900Boundary01024 screenB577900Rows00896_01024 :=
  screenB577900Block00896_00960.append screenB577900Block00960_01024

def screenB577900Rows00768_01024 : List CellEndpoint := screenB577900Rows00768_00896++screenB577900Rows00896_01024
theorem screenB577900Block00768_01024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00768 screenB577900Boundary01024 screenB577900Rows00768_01024 :=
  screenB577900Block00768_00896.append screenB577900Block00896_01024

def screenB577900Rows00512_01024 : List CellEndpoint := screenB577900Rows00512_00768++screenB577900Rows00768_01024
theorem screenB577900Block00512_01024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00512 screenB577900Boundary01024 screenB577900Rows00512_01024 :=
  screenB577900Block00512_00768.append screenB577900Block00768_01024

def screenB577900Rows00000_01024 : List CellEndpoint := screenB577900Rows00000_00512++screenB577900Rows00512_01024
theorem screenB577900Block00000_01024 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary01024 screenB577900Rows00000_01024 :=
  screenB577900Block00000_00512.append screenB577900Block00512_01024

end V8.RealModel.ScreenGrid
