import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows00000_00032 : List CellEndpoint := [
  ⟨7054343,8000000⟩,
  ⟨6858953,7205564⟩,
  ⟨6742135,7014231⟩,
  ⟨6658059,6899942⟩,
  ⟨6592136,6817735⟩,
  ⟨6537800,6753309⟩,
  ⟨6491520,6700228⟩,
  ⟨6451174,6655031⟩,
  ⟨6415384,6615640⟩,
  ⟨6383207,6580708⟩,
  ⟨6353965,6549308⟩,
  ⟨6327156,6520779⟩,
  ⟨6302398,6494629⟩,
  ⟨6279393,6470484⟩,
  ⟨6257903,6448053⟩,
  ⟨6237736,6427102⟩,
  ⟨6218736,6407445⟩,
  ⟨6200771,6388926⟩,
  ⟨6183732,6371420⟩,
  ⟨6167526,6354818⟩,
  ⟨6152072,6339029⟩,
  ⟨6137304,6323976⟩,
  ⟨6123160,6309592⟩,
  ⟨6109589,6295817⟩,
  ⟨6096545,6282602⟩,
  ⟨6083987,6269901⟩,
  ⟨6071880,6257676⟩,
  ⟨6060192,6245890⟩,
  ⟨6048894,6234513⟩,
  ⟨6037959,6223516⟩,
  ⟨6027365,6212875⟩,
  ⟨6017091,6202566⟩
]

theorem screenB570600Block00000_00032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary00032 screenB570600Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 0 screenB570600Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00032_00064 : List CellEndpoint := [
  ⟨6007117,6192569⟩,
  ⟨5997426,6182864⟩,
  ⟨5988001,6173436⟩,
  ⟨5978828,6164267⟩,
  ⟨5969894,6155345⟩,
  ⟨5961186,6146655⟩,
  ⟨5952692,6138185⟩,
  ⟨5944402,6129925⟩,
  ⟨5936307,6121864⟩,
  ⟨5928396,6113992⟩,
  ⟨5920662,6106301⟩,
  ⟨5913096,6098781⟩,
  ⟨5905692,6091426⟩,
  ⟨5898442,6084228⟩,
  ⟨5891339,6077181⟩,
  ⟨5884378,6070277⟩,
  ⟨5877553,6063512⟩,
  ⟨5870859,6056879⟩,
  ⟨5864290,6050373⟩,
  ⟨5857842,6043990⟩,
  ⟨5851510,6037724⟩,
  ⟨5845291,6031572⟩,
  ⟨5839179,6025529⟩,
  ⟨5833172,6019591⟩,
  ⟨5827265,6013755⟩,
  ⟨5821455,6008017⟩,
  ⟨5815739,6002374⟩,
  ⟨5810114,5996822⟩,
  ⟨5804578,5991358⟩,
  ⟨5799126,5985981⟩,
  ⟨5793756,5980686⟩,
  ⟨5788467,5975472⟩
]

theorem screenB570600Block00032_00064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00032 screenB570600Boundary00064 screenB570600Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 32 screenB570600Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00064_00096 : List CellEndpoint := [
  ⟨5783255,5970335⟩,
  ⟨5778119,5965274⟩,
  ⟨5773055,5960287⟩,
  ⟨5768063,5955370⟩,
  ⟨5763139,5950523⟩,
  ⟨5758282,5945743⟩,
  ⟨5753490,5941027⟩,
  ⟨5748762,5936376⟩,
  ⟨5744095,5931786⟩,
  ⟨5739488,5927256⟩,
  ⟨5734940,5922784⟩,
  ⟨5730448,5918369⟩,
  ⟨5726012,5914010⟩,
  ⟨5721630,5909705⟩,
  ⟨5717301,5905452⟩,
  ⟨5713023,5901250⟩,
  ⟨5708795,5897099⟩,
  ⟨5704616,5892997⟩,
  ⟨5700485,5888942⟩,
  ⟨5696401,5884934⟩,
  ⟨5692362,5880971⟩,
  ⟨5688368,5877052⟩,
  ⟨5684417,5873177⟩,
  ⟨5680509,5869345⟩,
  ⟨5676643,5865554⟩,
  ⟨5672818,5861803⟩,
  ⟨5669032,5858092⟩,
  ⟨5665285,5854420⟩,
  ⟨5661577,5850786⟩,
  ⟨5657906,5847189⟩,
  ⟨5654271,5843628⟩,
  ⟨5650673,5840104⟩
]

theorem screenB570600Block00064_00096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00064 screenB570600Boundary00096 screenB570600Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 64 screenB570600Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00096_00128 : List CellEndpoint := [
  ⟨5647109,5836614⟩,
  ⟨5643580,5833158⟩,
  ⟨5640085,5829736⟩,
  ⟨5636623,5826346⟩,
  ⟨5633194,5822989⟩,
  ⟨5629796,5819664⟩,
  ⟨5626429,5816369⟩,
  ⟨5623093,5813105⟩,
  ⟨5619788,5809871⟩,
  ⟨5616511,5806666⟩,
  ⟨5613264,5803489⟩,
  ⟨5610045,5800341⟩,
  ⟨5606854,5797221⟩,
  ⟨5603691,5794127⟩,
  ⟨5600555,5791061⟩,
  ⟨5597445,5788021⟩,
  ⟨5594361,5785006⟩,
  ⟨5591302,5782017⟩,
  ⟨5588269,5779052⟩,
  ⟨5585261,5776113⟩,
  ⟨5582277,5773197⟩,
  ⟨5579316,5770305⟩,
  ⟨5576380,5767436⟩,
  ⟨5573466,5764590⟩,
  ⟨5570575,5761766⟩,
  ⟨5567707,5758965⟩,
  ⟨5564860,5756185⟩,
  ⟨5562036,5753427⟩,
  ⟨5559232,5750690⟩,
  ⟨5556450,5747974⟩,
  ⟨5553688,5745278⟩,
  ⟨5550947,5742602⟩
]

theorem screenB570600Block00096_00128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00096 screenB570600Boundary00128 screenB570600Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 96 screenB570600Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00128_00160 : List CellEndpoint := [
  ⟨5548226,5739946⟩,
  ⟨5545524,5737310⟩,
  ⟨5542842,5734693⟩,
  ⟨5540180,5732094⟩,
  ⟨5537536,5729515⟩,
  ⟨5534910,5726954⟩,
  ⟨5532303,5724411⟩,
  ⟨5529715,5721885⟩,
  ⟨5527144,5719378⟩,
  ⟨5524590,5716887⟩,
  ⟨5522054,5714414⟩,
  ⟨5519535,5711958⟩,
  ⟨5517033,5709518⟩,
  ⟨5514548,5707095⟩,
  ⟨5512079,5704688⟩,
  ⟨5509626,5702296⟩,
  ⟨5507189,5699921⟩,
  ⟨5504768,5697561⟩,
  ⟨5502362,5695216⟩,
  ⟨5499972,5692887⟩,
  ⟨5497596,5690572⟩,
  ⟨5495236,5688272⟩,
  ⟨5492890,5685986⟩,
  ⟨5490559,5683715⟩,
  ⟨5488243,5681458⟩,
  ⟨5485940,5679215⟩,
  ⟨5483652,5676986⟩,
  ⟨5481377,5674770⟩,
  ⟨5479116,5672568⟩,
  ⟨5476869,5670379⟩,
  ⟨5474635,5668203⟩,
  ⟨5472414,5666040⟩
]

theorem screenB570600Block00128_00160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00128 screenB570600Boundary00160 screenB570600Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 128 screenB570600Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00160_00192 : List CellEndpoint := [
  ⟨5470205,5663890⟩,
  ⟨5468010,5661753⟩,
  ⟨5465828,5659628⟩,
  ⟨5463658,5657515⟩,
  ⟨5461500,5655415⟩,
  ⟨5459355,5653326⟩,
  ⟨5457222,5651250⟩,
  ⟨5455100,5649185⟩,
  ⟨5452991,5647132⟩,
  ⟨5450893,5645090⟩,
  ⟨5448807,5643060⟩,
  ⟨5446732,5641040⟩,
  ⟨5444668,5639032⟩,
  ⟨5442616,5637035⟩,
  ⟨5440575,5635049⟩,
  ⟨5438544,5633074⟩,
  ⟨5436525,5631109⟩,
  ⟨5434516,5629154⟩,
  ⟨5432517,5627210⟩,
  ⟨5430530,5625277⟩,
  ⟨5428552,5623353⟩,
  ⟨5426585,5621440⟩,
  ⟨5424627,5619536⟩,
  ⟨5422680,5617642⟩,
  ⟨5420743,5615758⟩,
  ⟨5418815,5613884⟩,
  ⟨5416897,5612019⟩,
  ⟨5414989,5610163⟩,
  ⟨5413090,5608317⟩,
  ⟨5411201,5606480⟩,
  ⟨5409321,5604652⟩,
  ⟨5407450,5602833⟩
]

theorem screenB570600Block00160_00192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00160 screenB570600Boundary00192 screenB570600Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 160 screenB570600Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00192_00224 : List CellEndpoint := [
  ⟨5405588,5601023⟩,
  ⟨5403735,5599222⟩,
  ⟨5401892,5597430⟩,
  ⟨5400057,5595647⟩,
  ⟨5398230,5593872⟩,
  ⟨5396413,5592105⟩,
  ⟨5394604,5590347⟩,
  ⟨5392804,5588597⟩,
  ⟨5391012,5586856⟩,
  ⟨5389228,5585123⟩,
  ⟨5387452,5583398⟩,
  ⟨5385685,5581680⟩,
  ⟨5383926,5579971⟩,
  ⟨5382175,5578270⟩,
  ⟨5380432,5576576⟩,
  ⟨5378696,5574890⟩,
  ⟨5376969,5573212⟩,
  ⟨5375249,5571542⟩,
  ⟨5373537,5569878⟩,
  ⟨5371832,5568223⟩,
  ⟨5370135,5566574⟩,
  ⟨5368446,5564933⟩,
  ⟨5366764,5563300⟩,
  ⟨5365089,5561673⟩,
  ⟨5363421,5560054⟩,
  ⟨5361761,5558441⟩,
  ⟨5360107,5556836⟩,
  ⟨5358461,5555237⟩,
  ⟨5356822,5553645⟩,
  ⟨5355190,5552060⟩,
  ⟨5353564,5550482⟩,
  ⟨5351945,5548911⟩
]

theorem screenB570600Block00192_00224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00192 screenB570600Boundary00224 screenB570600Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 192 screenB570600Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00224_00256 : List CellEndpoint := [
  ⟨5350333,5547346⟩,
  ⟨5348728,5545787⟩,
  ⟨5347130,5544235⟩,
  ⟨5345538,5542690⟩,
  ⟨5343952,5541151⟩,
  ⟨5342373,5539618⟩,
  ⟨5340801,5538092⟩,
  ⟨5339234,5536572⟩,
  ⟨5337674,5535058⟩,
  ⟨5336121,5533550⟩,
  ⟨5334573,5532048⟩,
  ⟨5333032,5530552⟩,
  ⟨5331497,5529062⟩,
  ⟨5329968,5527578⟩,
  ⟨5328444,5526100⟩,
  ⟨5326927,5524628⟩,
  ⟨5325416,5523162⟩,
  ⟨5323911,5521701⟩,
  ⟨5322411,5520246⟩,
  ⟨5320917,5518797⟩,
  ⟨5319429,5517353⟩,
  ⟨5317946,5515915⟩,
  ⟨5316470,5514482⟩,
  ⟨5314998,5513055⟩,
  ⟨5313533,5511633⟩,
  ⟨5312072,5510216⟩,
  ⟨5310618,5508805⟩,
  ⟨5309168,5507400⟩,
  ⟨5307724,5505999⟩,
  ⟨5306286,5504604⟩,
  ⟨5304852,5503213⟩,
  ⟨5303424,5501828⟩
]

theorem screenB570600Block00224_00256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00224 screenB570600Boundary00256 screenB570600Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 224 screenB570600Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00256_00288 : List CellEndpoint := [
  ⟨5302001,5500448⟩,
  ⟨5300583,5499074⟩,
  ⟨5299171,5497704⟩,
  ⟨5297763,5496339⟩,
  ⟨5296361,5494979⟩,
  ⟨5294963,5493624⟩,
  ⟨5293571,5492274⟩,
  ⟨5292183,5490928⟩,
  ⟨5290801,5489588⟩,
  ⟨5289423,5488252⟩,
  ⟨5288050,5486921⟩,
  ⟨5286682,5485594⟩,
  ⟨5285319,5484273⟩,
  ⟨5283960,5482956⟩,
  ⟨5282606,5481643⟩,
  ⟨5281257,5480335⟩,
  ⟨5279912,5479032⟩,
  ⟨5278572,5477733⟩,
  ⟨5277237,5476438⟩,
  ⟨5275906,5475148⟩,
  ⟨5274579,5473863⟩,
  ⟨5273257,5472581⟩,
  ⟨5271940,5471304⟩,
  ⟨5270627,5470032⟩,
  ⟨5269318,5468763⟩,
  ⟨5268013,5467499⟩,
  ⟨5266713,5466239⟩,
  ⟨5265418,5464984⟩,
  ⟨5264126,5463732⟩,
  ⟨5262839,5462485⟩,
  ⟨5261556,5461241⟩,
  ⟨5260277,5460002⟩
]

theorem screenB570600Block00256_00288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00256 screenB570600Boundary00288 screenB570600Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 256 screenB570600Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00288_00320 : List CellEndpoint := [
  ⟨5259002,5458767⟩,
  ⟨5257731,5457536⟩,
  ⟨5256464,5456309⟩,
  ⟨5255202,5455085⟩,
  ⟨5253943,5453866⟩,
  ⟨5252689,5452651⟩,
  ⟨5251438,5451439⟩,
  ⟨5250192,5450232⟩,
  ⟨5248949,5449028⟩,
  ⟨5247710,5447828⟩,
  ⟨5246476,5446632⟩,
  ⟨5245245,5445439⟩,
  ⟨5244017,5444251⟩,
  ⟨5242794,5443066⟩,
  ⟨5241574,5441884⟩,
  ⟨5240359,5440707⟩,
  ⟨5239146,5439533⟩,
  ⟨5237938,5438362⟩,
  ⟨5236733,5437196⟩,
  ⟨5235532,5436033⟩,
  ⟨5234335,5434873⟩,
  ⟨5233141,5433717⟩,
  ⟨5231951,5432564⟩,
  ⟨5230764,5431415⟩,
  ⟨5229581,5430269⟩,
  ⟨5228401,5429127⟩,
  ⟨5227225,5427988⟩,
  ⟨5226053,5426853⟩,
  ⟨5224883,5425721⟩,
  ⟨5223718,5424592⟩,
  ⟨5222555,5423467⟩,
  ⟨5221397,5422345⟩
]

theorem screenB570600Block00288_00320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00288 screenB570600Boundary00320 screenB570600Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 288 screenB570600Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00320_00352 : List CellEndpoint := [
  ⟨5220241,5421226⟩,
  ⟨5219089,5420111⟩,
  ⟨5217940,5418998⟩,
  ⟨5216794,5417889⟩,
  ⟨5215652,5416784⟩,
  ⟨5214513,5415681⟩,
  ⟨5213378,5414582⟩,
  ⟨5212245,5413485⟩,
  ⟨5211116,5412392⟩,
  ⟨5209990,5411302⟩,
  ⟨5208867,5410216⟩,
  ⟨5207747,5409132⟩,
  ⟨5206631,5408051⟩,
  ⟨5205517,5406973⟩,
  ⟨5204407,5405899⟩,
  ⟨5203300,5404827⟩,
  ⟨5202196,5403758⟩,
  ⟨5201095,5402693⟩,
  ⟨5199996,5401630⟩,
  ⟨5198901,5400570⟩,
  ⟨5197809,5399514⟩,
  ⟨5196720,5398460⟩,
  ⟨5195634,5397409⟩,
  ⟨5194551,5396361⟩,
  ⟨5193471,5395315⟩,
  ⟨5192393,5394273⟩,
  ⟨5191319,5393233⟩,
  ⟨5190248,5392196⟩,
  ⟨5189179,5391162⟩,
  ⟨5188113,5390131⟩,
  ⟨5187050,5389103⟩,
  ⟨5185990,5388077⟩
]

theorem screenB570600Block00320_00352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00320 screenB570600Boundary00352 screenB570600Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 320 screenB570600Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00352_00384 : List CellEndpoint := [
  ⟨5184933,5387054⟩,
  ⟨5183878,5386034⟩,
  ⟨5182826,5385016⟩,
  ⟨5181777,5384001⟩,
  ⟨5180731,5382989⟩,
  ⟨5179687,5381980⟩,
  ⟨5178647,5380973⟩,
  ⟨5177609,5379969⟩,
  ⟨5176573,5378967⟩,
  ⟨5175540,5377968⟩,
  ⟨5174510,5376972⟩,
  ⟨5173483,5375978⟩,
  ⟨5172458,5374986⟩,
  ⟨5171436,5373998⟩,
  ⟨5170416,5373011⟩,
  ⟨5169399,5372028⟩,
  ⟨5168385,5371047⟩,
  ⟨5167373,5370068⟩,
  ⟨5166363,5369092⟩,
  ⟨5165356,5368118⟩,
  ⟨5164352,5367147⟩,
  ⟨5163350,5366178⟩,
  ⟨5162351,5365212⟩,
  ⟨5161354,5364248⟩,
  ⟨5160360,5363286⟩,
  ⟨5159368,5362327⟩,
  ⟨5158379,5361370⟩,
  ⟨5157391,5360416⟩,
  ⟨5156407,5359463⟩,
  ⟨5155425,5358514⟩,
  ⟨5154445,5357566⟩,
  ⟨5153467,5356621⟩
]

theorem screenB570600Block00352_00384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00352 screenB570600Boundary00384 screenB570600Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 352 screenB570600Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00384_00416 : List CellEndpoint := [
  ⟨5152492,5355678⟩,
  ⟨5151520,5354738⟩,
  ⟨5150549,5353800⟩,
  ⟨5149581,5352864⟩,
  ⟨5148616,5351930⟩,
  ⟨5147652,5350999⟩,
  ⟨5146691,5350070⟩,
  ⟨5145732,5349143⟩,
  ⟨5144776,5348218⟩,
  ⟨5143822,5347295⟩,
  ⟨5142870,5346375⟩,
  ⟨5141920,5345457⟩,
  ⟨5140972,5344541⟩,
  ⟨5140027,5343627⟩,
  ⟨5139084,5342716⟩,
  ⟨5138143,5341806⟩,
  ⟨5137204,5340899⟩,
  ⟨5136268,5339993⟩,
  ⟨5135333,5339090⟩,
  ⟨5134401,5338189⟩,
  ⟨5133471,5337290⟩,
  ⟨5132543,5336393⟩,
  ⟨5131617,5335499⟩,
  ⟨5130694,5334606⟩,
  ⟨5129772,5333715⟩,
  ⟨5128852,5332826⟩,
  ⟨5127935,5331940⟩,
  ⟨5127020,5331055⟩,
  ⟨5126107,5330173⟩,
  ⟨5125195,5329292⟩,
  ⟨5124286,5328414⟩,
  ⟨5123379,5327537⟩
]

theorem screenB570600Block00384_00416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00384 screenB570600Boundary00416 screenB570600Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 384 screenB570600Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00416_00448 : List CellEndpoint := [
  ⟨5122474,5326662⟩,
  ⟨5121571,5325790⟩,
  ⟨5120670,5324919⟩,
  ⟨5119771,5324050⟩,
  ⟨5118874,5323183⟩,
  ⟨5117979,5322318⟩,
  ⟨5117086,5321455⟩,
  ⟨5116194,5320594⟩,
  ⟨5115305,5319735⟩,
  ⟨5114418,5318878⟩,
  ⟨5113533,5318023⟩,
  ⟨5112649,5317169⟩,
  ⟨5111768,5316317⟩,
  ⟨5110888,5315468⟩,
  ⟨5110011,5314620⟩,
  ⟨5109135,5313774⟩,
  ⟨5108261,5312929⟩,
  ⟨5107389,5312087⟩,
  ⟨5106519,5311246⟩,
  ⟨5105651,5310408⟩,
  ⟨5104784,5309571⟩,
  ⟨5103920,5308735⟩,
  ⟨5103057,5307902⟩,
  ⟨5102196,5307070⟩,
  ⟨5101337,5306241⟩,
  ⟨5100480,5305412⟩,
  ⟨5099624,5304586⟩,
  ⟨5098770,5303762⟩,
  ⟨5097919,5302939⟩,
  ⟨5097068,5302118⟩,
  ⟨5096220,5301298⟩,
  ⟨5095373,5300480⟩
]

theorem screenB570600Block00416_00448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00416 screenB570600Boundary00448 screenB570600Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 416 screenB570600Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00448_00480 : List CellEndpoint := [
  ⟨5094529,5299665⟩,
  ⟨5093686,5298850⟩,
  ⟨5092844,5298038⟩,
  ⟨5092005,5297227⟩,
  ⟨5091167,5296418⟩,
  ⟨5090331,5295610⟩,
  ⟨5089496,5294804⟩,
  ⟨5088663,5294000⟩,
  ⟨5087832,5293197⟩,
  ⟨5087003,5292396⟩,
  ⟨5086175,5291597⟩,
  ⟨5085349,5290800⟩,
  ⟨5084525,5290003⟩,
  ⟨5083702,5289209⟩,
  ⟨5082881,5288416⟩,
  ⟨5082062,5287625⟩,
  ⟨5081244,5286835⟩,
  ⟨5080428,5286047⟩,
  ⟨5079614,5285261⟩,
  ⟨5078801,5284476⟩,
  ⟨5077990,5283693⟩,
  ⟨5077180,5282911⟩,
  ⟨5076372,5282131⟩,
  ⟨5075566,5281352⟩,
  ⟨5074761,5280575⟩,
  ⟨5073958,5279800⟩,
  ⟨5073156,5279026⟩,
  ⟨5072356,5278253⟩,
  ⟨5071557,5277482⟩,
  ⟨5070760,5276713⟩,
  ⟨5069965,5275945⟩,
  ⟨5069171,5275179⟩
]

theorem screenB570600Block00448_00480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00448 screenB570600Boundary00480 screenB570600Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 448 screenB570600Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00480_00512 : List CellEndpoint := [
  ⟨5068379,5274414⟩,
  ⟨5067588,5273650⟩,
  ⟨5066798,5272888⟩,
  ⟨5066011,5272128⟩,
  ⟨5065224,5271369⟩,
  ⟨5064440,5270611⟩,
  ⟨5063656,5269855⟩,
  ⟨5062875,5269100⟩,
  ⟨5062094,5268347⟩,
  ⟨5061315,5267595⟩,
  ⟨5060538,5266845⟩,
  ⟨5059762,5266096⟩,
  ⟨5058988,5265349⟩,
  ⟨5058215,5264603⟩,
  ⟨5057443,5263858⟩,
  ⟨5056673,5263115⟩,
  ⟨5055905,5262373⟩,
  ⟨5055138,5261632⟩,
  ⟨5054372,5260893⟩,
  ⟨5053608,5260156⟩,
  ⟨5052845,5259419⟩,
  ⟨5052083,5258685⟩,
  ⟨5051323,5257951⟩,
  ⟨5050564,5257219⟩,
  ⟨5049807,5256488⟩,
  ⟨5049051,5255759⟩,
  ⟨5048297,5255030⟩,
  ⟨5047544,5254304⟩,
  ⟨5046792,5253578⟩,
  ⟨5046042,5252854⟩,
  ⟨5045293,5252131⟩,
  ⟨5044545,5251410⟩
]

theorem screenB570600Block00480_00512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00480 screenB570600Boundary00512 screenB570600Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 480 screenB570600Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00512_00544 : List CellEndpoint := [
  ⟨5043799,5250690⟩,
  ⟨5043054,5249971⟩,
  ⟨5042310,5249253⟩,
  ⟨5041568,5248537⟩,
  ⟨5040827,5247822⟩,
  ⟨5040088,5247109⟩,
  ⟨5039349,5246396⟩,
  ⟨5038612,5245685⟩,
  ⟨5037877,5244976⟩,
  ⟨5037143,5244267⟩,
  ⟨5036410,5243560⟩,
  ⟨5035678,5242854⟩,
  ⟨5034947,5242149⟩,
  ⟨5034218,5241446⟩,
  ⟨5033491,5240744⟩,
  ⟨5032764,5240043⟩,
  ⟨5032039,5239343⟩,
  ⟨5031315,5238644⟩,
  ⟨5030592,5237947⟩,
  ⟨5029871,5237251⟩,
  ⟨5029150,5236556⟩,
  ⟨5028431,5235863⟩,
  ⟨5027714,5235171⟩,
  ⟨5026997,5234479⟩,
  ⟨5026282,5233789⟩,
  ⟨5025568,5233101⟩,
  ⟨5024855,5232413⟩,
  ⟨5024144,5231727⟩,
  ⟨5023434,5231042⟩,
  ⟨5022724,5230358⟩,
  ⟨5022017,5229675⟩,
  ⟨5021310,5228993⟩
]

theorem screenB570600Block00512_00544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00512 screenB570600Boundary00544 screenB570600Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 512 screenB570600Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00544_00576 : List CellEndpoint := [
  ⟨5020605,5228313⟩,
  ⟨5019900,5227634⟩,
  ⟨5019197,5226955⟩,
  ⟨5018495,5226278⟩,
  ⟨5017795,5225603⟩,
  ⟨5017095,5224928⟩,
  ⟨5016397,5224254⟩,
  ⟨5015700,5223582⟩,
  ⟨5015004,5222911⟩,
  ⟨5014309,5222241⟩,
  ⟨5013615,5221572⟩,
  ⟨5012923,5220904⟩,
  ⟨5012232,5220237⟩,
  ⟨5011542,5219572⟩,
  ⟨5010852,5218907⟩,
  ⟨5010165,5218244⟩,
  ⟨5009478,5217581⟩,
  ⟨5008792,5216920⟩,
  ⟨5008108,5216260⟩,
  ⟨5007425,5215601⟩,
  ⟨5006742,5214943⟩,
  ⟨5006061,5214287⟩,
  ⟨5005381,5213631⟩,
  ⟨5004702,5212976⟩,
  ⟨5004025,5212323⟩,
  ⟨5003348,5211670⟩,
  ⟨5002672,5211019⟩,
  ⟨5001998,5210368⟩,
  ⟨5001325,5209719⟩,
  ⟨5000652,5209071⟩,
  ⟨4999981,5208424⟩,
  ⟨4999311,5207778⟩
]

theorem screenB570600Block00544_00576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00544 screenB570600Boundary00576 screenB570600Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 544 screenB570600Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00576_00608 : List CellEndpoint := [
  ⟨4998642,5207133⟩,
  ⟨4997974,5206489⟩,
  ⟨4997307,5205846⟩,
  ⟨4996641,5205204⟩,
  ⟨4995977,5204563⟩,
  ⟨4995313,5203923⟩,
  ⟨4994650,5203284⟩,
  ⟨4993989,5202646⟩,
  ⟨4993328,5202009⟩,
  ⟨4992669,5201374⟩,
  ⟨4992010,5200739⟩,
  ⟨4991353,5200105⟩,
  ⟨4990697,5199472⟩,
  ⟨4990041,5198841⟩,
  ⟨4989387,5198210⟩,
  ⟨4988734,5197580⟩,
  ⟨4988082,5196951⟩,
  ⟨4987430,5196323⟩,
  ⟨4986780,5195697⟩,
  ⟨4986131,5195071⟩,
  ⟨4985483,5194446⟩,
  ⟨4984836,5193822⟩,
  ⟨4984189,5193199⟩,
  ⟨4983544,5192577⟩,
  ⟨4982900,5191956⟩,
  ⟨4982257,5191336⟩,
  ⟨4981615,5190717⟩,
  ⟨4980974,5190099⟩,
  ⟨4980333,5189482⟩,
  ⟨4979694,5188866⟩,
  ⟨4979056,5188251⟩,
  ⟨4978419,5187637⟩
]

theorem screenB570600Block00576_00608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00576 screenB570600Boundary00608 screenB570600Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 576 screenB570600Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00608_00640 : List CellEndpoint := [
  ⟨4977782,5187023⟩,
  ⟨4977147,5186411⟩,
  ⟨4976512,5185800⟩,
  ⟨4975879,5185189⟩,
  ⟨4975247,5184579⟩,
  ⟨4974615,5183971⟩,
  ⟨4973985,5183363⟩,
  ⟨4973355,5182756⟩,
  ⟨4972726,5182150⟩,
  ⟨4972099,5181546⟩,
  ⟨4971472,5180941⟩,
  ⟨4970846,5180338⟩,
  ⟨4970221,5179736⟩,
  ⟨4969597,5179135⟩,
  ⟨4968974,5178534⟩,
  ⟨4968352,5177935⟩,
  ⟨4967731,5177336⟩,
  ⟨4967111,5176739⟩,
  ⟨4966491,5176142⟩,
  ⟨4965873,5175546⟩,
  ⟨4965255,5174951⟩,
  ⟨4964639,5174357⟩,
  ⟨4964023,5173763⟩,
  ⟨4963408,5173171⟩,
  ⟨4962794,5172579⟩,
  ⟨4962181,5171989⟩,
  ⟨4961569,5171399⟩,
  ⟨4960958,5170810⟩,
  ⟨4960348,5170222⟩,
  ⟨4959738,5169635⟩,
  ⟨4959130,5169048⟩,
  ⟨4958522,5168463⟩
]

theorem screenB570600Block00608_00640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00608 screenB570600Boundary00640 screenB570600Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 608 screenB570600Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00640_00672 : List CellEndpoint := [
  ⟨4957915,5167878⟩,
  ⟨4957309,5167294⟩,
  ⟨4956704,5166711⟩,
  ⟨4956100,5166129⟩,
  ⟨4955497,5165548⟩,
  ⟨4954894,5164968⟩,
  ⟨4954293,5164388⟩,
  ⟨4953692,5163809⟩,
  ⟨4953092,5163231⟩,
  ⟨4952493,5162654⟩,
  ⟨4951895,5162078⟩,
  ⟨4951298,5161503⟩,
  ⟨4950701,5160928⟩,
  ⟨4950106,5160354⟩,
  ⟨4949511,5159781⟩,
  ⟨4948917,5159209⟩,
  ⟨4948324,5158638⟩,
  ⟨4947732,5158067⟩,
  ⟨4947141,5157498⟩,
  ⟨4946550,5156929⟩,
  ⟨4945960,5156361⟩,
  ⟨4945371,5155793⟩,
  ⟨4944783,5155227⟩,
  ⟨4944196,5154661⟩,
  ⟨4943610,5154096⟩,
  ⟨4943024,5153532⟩,
  ⟨4942439,5152969⟩,
  ⟨4941855,5152406⟩,
  ⟨4941272,5151844⟩,
  ⟨4940690,5151283⟩,
  ⟨4940108,5150723⟩,
  ⟨4939527,5150164⟩
]

theorem screenB570600Block00640_00672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00640 screenB570600Boundary00672 screenB570600Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 640 screenB570600Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00672_00704 : List CellEndpoint := [
  ⟨4938947,5149605⟩,
  ⟨4938368,5149047⟩,
  ⟨4937790,5148490⟩,
  ⟨4937212,5147934⟩,
  ⟨4936635,5147378⟩,
  ⟨4936059,5146824⟩,
  ⟨4935484,5146270⟩,
  ⟨4934910,5145716⟩,
  ⟨4934336,5145164⟩,
  ⟨4933763,5144612⟩,
  ⟨4933191,5144061⟩,
  ⟨4932620,5143511⟩,
  ⟨4932049,5142961⟩,
  ⟨4931479,5142413⟩,
  ⟨4930910,5141865⟩,
  ⟨4930342,5141317⟩,
  ⟨4929775,5140771⟩,
  ⟨4929208,5140225⟩,
  ⟨4928642,5139680⟩,
  ⟨4928077,5139136⟩,
  ⟨4927512,5138592⟩,
  ⟨4926949,5138049⟩,
  ⟨4926386,5137507⟩,
  ⟨4925823,5136966⟩,
  ⟨4925262,5136425⟩,
  ⟨4924701,5135885⟩,
  ⟨4924141,5135346⟩,
  ⟨4923582,5134808⟩,
  ⟨4923024,5134270⟩,
  ⟨4922466,5133733⟩,
  ⟨4921909,5133196⟩,
  ⟨4921353,5132661⟩
]

theorem screenB570600Block00672_00704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00672 screenB570600Boundary00704 screenB570600Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 672 screenB570600Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00704_00736 : List CellEndpoint := [
  ⟨4920797,5132126⟩,
  ⟨4920242,5131592⟩,
  ⟨4919688,5131058⟩,
  ⟨4919135,5130525⟩,
  ⟨4918582,5129993⟩,
  ⟨4918030,5129462⟩,
  ⟨4917479,5128931⟩,
  ⟨4916929,5128401⟩,
  ⟨4916379,5127872⟩,
  ⟨4915830,5127343⟩,
  ⟨4915282,5126815⟩,
  ⟨4914734,5126288⟩,
  ⟨4914187,5125761⟩,
  ⟨4913641,5125236⟩,
  ⟨4913095,5124710⟩,
  ⟨4912550,5124186⟩,
  ⟨4912006,5123662⟩,
  ⟨4911463,5123139⟩,
  ⟨4910920,5122616⟩,
  ⟨4910378,5122095⟩,
  ⟨4909837,5121573⟩,
  ⟨4909296,5121053⟩,
  ⟨4908756,5120533⟩,
  ⟨4908217,5120014⟩,
  ⟨4907679,5119496⟩,
  ⟨4907141,5118978⟩,
  ⟨4906603,5118461⟩,
  ⟨4906067,5117944⟩,
  ⟨4905531,5117428⟩,
  ⟨4904996,5116913⟩,
  ⟨4904461,5116399⟩,
  ⟨4903928,5115885⟩
]

theorem screenB570600Block00704_00736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00704 screenB570600Boundary00736 screenB570600Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 704 screenB570600Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00736_00768 : List CellEndpoint := [
  ⟨4903394,5115372⟩,
  ⟨4902862,5114859⟩,
  ⟨4902330,5114347⟩,
  ⟨4901799,5113836⟩,
  ⟨4901268,5113325⟩,
  ⟨4900739,5112815⟩,
  ⟨4900209,5112306⟩,
  ⟨4899681,5111797⟩,
  ⟨4899153,5111289⟩,
  ⟨4898626,5110782⟩,
  ⟨4898099,5110275⟩,
  ⟨4897574,5109769⟩,
  ⟨4897048,5109263⟩,
  ⟨4896524,5108758⟩,
  ⟨4896000,5108254⟩,
  ⟨4895476,5107750⟩,
  ⟨4894954,5107247⟩,
  ⟨4894432,5106745⟩,
  ⟨4893910,5106243⟩,
  ⟨4893390,5105742⟩,
  ⟨4892870,5105241⟩,
  ⟨4892350,5104741⟩,
  ⟨4891831,5104242⟩,
  ⟨4891313,5103743⟩,
  ⟨4890796,5103245⟩,
  ⟨4890279,5102748⟩,
  ⟨4889762,5102251⟩,
  ⟨4889247,5101754⟩,
  ⟨4888732,5101259⟩,
  ⟨4888217,5100764⟩,
  ⟨4887703,5100269⟩,
  ⟨4887190,5099775⟩
]

theorem screenB570600Block00736_00768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00736 screenB570600Boundary00768 screenB570600Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 736 screenB570600Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00768_00800 : List CellEndpoint := [
  ⟨4886677,5099282⟩,
  ⟨4886166,5098789⟩,
  ⟨4885654,5098297⟩,
  ⟨4885143,5097806⟩,
  ⟨4884633,5097315⟩,
  ⟨4884124,5096825⟩,
  ⟨4883615,5096335⟩,
  ⟨4883107,5095846⟩,
  ⟨4882599,5095357⟩,
  ⟨4882092,5094869⟩,
  ⟨4881585,5094382⟩,
  ⟨4881079,5093895⟩,
  ⟨4880574,5093409⟩,
  ⟨4880069,5092923⟩,
  ⟨4879565,5092438⟩,
  ⟨4879062,5091954⟩,
  ⟨4878559,5091470⟩,
  ⟨4878057,5090987⟩,
  ⟨4877555,5090504⟩,
  ⟨4877054,5090022⟩,
  ⟨4876553,5089540⟩,
  ⟨4876053,5089059⟩,
  ⟨4875554,5088579⟩,
  ⟨4875055,5088099⟩,
  ⟨4874557,5087619⟩,
  ⟨4874059,5087141⟩,
  ⟨4873562,5086662⟩,
  ⟨4873066,5086185⟩,
  ⟨4872570,5085708⟩,
  ⟨4872075,5085231⟩,
  ⟨4871580,5084755⟩,
  ⟨4871086,5084280⟩
]

theorem screenB570600Block00768_00800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00768 screenB570600Boundary00800 screenB570600Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 768 screenB570600Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00800_00832 : List CellEndpoint := [
  ⟨4870592,5083805⟩,
  ⟨4870099,5083331⟩,
  ⟨4869607,5082857⟩,
  ⟨4869115,5082384⟩,
  ⟨4868623,5081911⟩,
  ⟨4868133,5081439⟩,
  ⟨4867642,5080967⟩,
  ⟨4867153,5080496⟩,
  ⟨4866664,5080026⟩,
  ⟨4866175,5079556⟩,
  ⟨4865687,5079086⟩,
  ⟨4865200,5078617⟩,
  ⟨4864713,5078149⟩,
  ⟨4864227,5077681⟩,
  ⟨4863741,5077214⟩,
  ⟨4863256,5076747⟩,
  ⟨4862771,5076281⟩,
  ⟨4862287,5075815⟩,
  ⟨4861803,5075350⟩,
  ⟨4861320,5074886⟩,
  ⟨4860838,5074422⟩,
  ⟨4860356,5073958⟩,
  ⟨4859875,5073495⟩,
  ⟨4859394,5073032⟩,
  ⟨4858913,5072570⟩,
  ⟨4858434,5072109⟩,
  ⟨4857954,5071648⟩,
  ⟨4857476,5071188⟩,
  ⟨4856998,5070728⟩,
  ⟨4856520,5070268⟩,
  ⟨4856043,5069809⟩,
  ⟨4855566,5069351⟩
]

theorem screenB570600Block00800_00832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00800 screenB570600Boundary00832 screenB570600Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 800 screenB570600Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00832_00864 : List CellEndpoint := [
  ⟨4855090,5068893⟩,
  ⟨4854615,5068436⟩,
  ⟨4854140,5067979⟩,
  ⟨4853665,5067523⟩,
  ⟨4853191,5067067⟩,
  ⟨4852718,5066612⟩,
  ⟨4852245,5066157⟩,
  ⟨4851773,5065702⟩,
  ⟨4851301,5065249⟩,
  ⟨4850830,5064795⟩,
  ⟨4850359,5064343⟩,
  ⟨4849888,5063890⟩,
  ⟨4849419,5063438⟩,
  ⟨4848949,5062987⟩,
  ⟨4848481,5062536⟩,
  ⟨4848012,5062086⟩,
  ⟨4847545,5061636⟩,
  ⟨4847077,5061187⟩,
  ⟨4846611,5060738⟩,
  ⟨4846144,5060290⟩,
  ⟨4845679,5059842⟩,
  ⟨4845214,5059395⟩,
  ⟨4844749,5058948⟩,
  ⟨4844285,5058501⟩,
  ⟨4843821,5058055⟩,
  ⟨4843358,5057610⟩,
  ⟨4842895,5057165⟩,
  ⟨4842433,5056721⟩,
  ⟨4841971,5056277⟩,
  ⟨4841510,5055833⟩,
  ⟨4841049,5055390⟩,
  ⟨4840589,5054948⟩
]

theorem screenB570600Block00832_00864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00832 screenB570600Boundary00864 screenB570600Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 832 screenB570600Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00864_00896 : List CellEndpoint := [
  ⟨4840129,5054505⟩,
  ⟨4839670,5054064⟩,
  ⟨4839211,5053623⟩,
  ⟨4838753,5053182⟩,
  ⟨4838295,5052742⟩,
  ⟨4837838,5052302⟩,
  ⟨4837381,5051863⟩,
  ⟨4836925,5051424⟩,
  ⟨4836469,5050986⟩,
  ⟨4836014,5050548⟩,
  ⟨4835559,5050111⟩,
  ⟨4835104,5049674⟩,
  ⟨4834650,5049238⟩,
  ⟨4834197,5048802⟩,
  ⟨4833744,5048366⟩,
  ⟨4833292,5047931⟩,
  ⟨4832840,5047496⟩,
  ⟨4832388,5047062⟩,
  ⟨4831937,5046629⟩,
  ⟨4831486,5046195⟩,
  ⟨4831036,5045763⟩,
  ⟨4830587,5045330⟩,
  ⟨4830137,5044899⟩,
  ⟨4829689,5044467⟩,
  ⟨4829240,5044036⟩,
  ⟨4828793,5043606⟩,
  ⟨4828345,5043176⟩,
  ⟨4827898,5042746⟩,
  ⟨4827452,5042317⟩,
  ⟨4827006,5041888⟩,
  ⟨4826561,5041460⟩,
  ⟨4826116,5041032⟩
]

theorem screenB570600Block00864_00896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00864 screenB570600Boundary00896 screenB570600Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 864 screenB570600Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00896_00928 : List CellEndpoint := [
  ⟨4825671,5040605⟩,
  ⟨4825227,5040178⟩,
  ⟨4824783,5039751⟩,
  ⟨4824340,5039325⟩,
  ⟨4823897,5038900⟩,
  ⟨4823455,5038475⟩,
  ⟨4823013,5038050⟩,
  ⟨4822572,5037626⟩,
  ⟨4822131,5037202⟩,
  ⟨4821691,5036778⟩,
  ⟨4821251,5036355⟩,
  ⟨4820811,5035933⟩,
  ⟨4820372,5035511⟩,
  ⟨4819933,5035089⟩,
  ⟨4819495,5034668⟩,
  ⟨4819057,5034247⟩,
  ⟨4818620,5033827⟩,
  ⟨4818183,5033407⟩,
  ⟨4817746,5032987⟩,
  ⟨4817310,5032568⟩,
  ⟨4816875,5032149⟩,
  ⟨4816440,5031731⟩,
  ⟨4816005,5031313⟩,
  ⟨4815571,5030896⟩,
  ⟨4815137,5030479⟩,
  ⟨4814703,5030062⟩,
  ⟨4814270,5029646⟩,
  ⟨4813838,5029230⟩,
  ⟨4813406,5028815⟩,
  ⟨4812974,5028400⟩,
  ⟨4812543,5027986⟩,
  ⟨4812112,5027572⟩
]

theorem screenB570600Block00896_00928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00896 screenB570600Boundary00928 screenB570600Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 896 screenB570600Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00928_00960 : List CellEndpoint := [
  ⟨4811682,5027158⟩,
  ⟨4811252,5026745⟩,
  ⟨4810822,5026332⟩,
  ⟨4810393,5025920⟩,
  ⟨4809964,5025508⟩,
  ⟨4809536,5025096⟩,
  ⟨4809108,5024685⟩,
  ⟨4808681,5024274⟩,
  ⟨4808254,5023864⟩,
  ⟨4807827,5023454⟩,
  ⟨4807401,5023044⟩,
  ⟨4806975,5022635⟩,
  ⟨4806550,5022226⟩,
  ⟨4806125,5021818⟩,
  ⟨4805701,5021410⟩,
  ⟨4805276,5021003⟩,
  ⟨4804853,5020595⟩,
  ⟨4804430,5020189⟩,
  ⟨4804007,5019782⟩,
  ⟨4803584,5019376⟩,
  ⟨4803162,5018971⟩,
  ⟨4802741,5018566⟩,
  ⟨4802319,5018161⟩,
  ⟨4801899,5017757⟩,
  ⟨4801478,5017353⟩,
  ⟨4801058,5016949⟩,
  ⟨4800639,5016546⟩,
  ⟨4800220,5016143⟩,
  ⟨4799801,5015741⟩,
  ⟨4799383,5015339⟩,
  ⟨4798965,5014937⟩,
  ⟨4798547,5014536⟩
]

theorem screenB570600Block00928_00960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00928 screenB570600Boundary00960 screenB570600Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 928 screenB570600Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00960_00992 : List CellEndpoint := [
  ⟨4798130,5014135⟩,
  ⟨4797713,5013735⟩,
  ⟨4797297,5013335⟩,
  ⟨4796881,5012935⟩,
  ⟨4796465,5012536⟩,
  ⟨4796050,5012137⟩,
  ⟨4795635,5011738⟩,
  ⟨4795221,5011340⟩,
  ⟨4794807,5010943⟩,
  ⟨4794393,5010545⟩,
  ⟨4793980,5010148⟩,
  ⟨4793568,5009752⟩,
  ⟨4793155,5009355⟩,
  ⟨4792743,5008960⟩,
  ⟨4792331,5008564⟩,
  ⟨4791920,5008169⟩,
  ⟨4791509,5007774⟩,
  ⟨4791099,5007380⟩,
  ⟨4790689,5006986⟩,
  ⟨4790279,5006592⟩,
  ⟨4789870,5006199⟩,
  ⟨4789461,5005806⟩,
  ⟨4789053,5005414⟩,
  ⟨4788644,5005022⟩,
  ⟨4788237,5004630⟩,
  ⟨4787829,5004239⟩,
  ⟨4787422,5003848⟩,
  ⟨4787016,5003457⟩,
  ⟨4786609,5003067⟩,
  ⟨4786204,5002677⟩,
  ⟨4785798,5002287⟩,
  ⟨4785393,5001898⟩
]

theorem screenB570600Block00960_00992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00960 screenB570600Boundary00992 screenB570600Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 960 screenB570600Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00992_01024 : List CellEndpoint := [
  ⟨4784988,5001509⟩,
  ⟨4784584,5001121⟩,
  ⟨4784180,5000733⟩,
  ⟨4783776,5000345⟩,
  ⟨4783373,4999958⟩,
  ⟨4782970,4999571⟩,
  ⟨4782568,4999184⟩,
  ⟨4782166,4998798⟩,
  ⟨4781764,4998412⟩,
  ⟨4781363,4998026⟩,
  ⟨4780962,4997641⟩,
  ⟨4780561,4997256⟩,
  ⟨4780161,4996872⟩,
  ⟨4779761,4996488⟩,
  ⟨4779361,4996104⟩,
  ⟨4778962,4995721⟩,
  ⟨4778563,4995338⟩,
  ⟨4778165,4994955⟩,
  ⟨4777767,4994572⟩,
  ⟨4777369,4994190⟩,
  ⟨4776972,4993809⟩,
  ⟨4776575,4993427⟩,
  ⟨4776178,4993047⟩,
  ⟨4775782,4992666⟩,
  ⟨4775386,4992286⟩,
  ⟨4774990,4991906⟩,
  ⟨4774595,4991526⟩,
  ⟨4774200,4991147⟩,
  ⟨4773806,4990768⟩,
  ⟨4773412,4990390⟩,
  ⟨4773018,4990011⟩,
  ⟨4772625,4989633⟩
]

theorem screenB570600Block00992_01024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00992 screenB570600Boundary01024 screenB570600Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 992 screenB570600Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows00000_00064 : List CellEndpoint := screenB570600Rows00000_00032++screenB570600Rows00032_00064
theorem screenB570600Block00000_00064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary00064 screenB570600Rows00000_00064 :=
  screenB570600Block00000_00032.append screenB570600Block00032_00064

def screenB570600Rows00064_00128 : List CellEndpoint := screenB570600Rows00064_00096++screenB570600Rows00096_00128
theorem screenB570600Block00064_00128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00064 screenB570600Boundary00128 screenB570600Rows00064_00128 :=
  screenB570600Block00064_00096.append screenB570600Block00096_00128

def screenB570600Rows00000_00128 : List CellEndpoint := screenB570600Rows00000_00064++screenB570600Rows00064_00128
theorem screenB570600Block00000_00128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary00128 screenB570600Rows00000_00128 :=
  screenB570600Block00000_00064.append screenB570600Block00064_00128

def screenB570600Rows00128_00192 : List CellEndpoint := screenB570600Rows00128_00160++screenB570600Rows00160_00192
theorem screenB570600Block00128_00192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00128 screenB570600Boundary00192 screenB570600Rows00128_00192 :=
  screenB570600Block00128_00160.append screenB570600Block00160_00192

def screenB570600Rows00192_00256 : List CellEndpoint := screenB570600Rows00192_00224++screenB570600Rows00224_00256
theorem screenB570600Block00192_00256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00192 screenB570600Boundary00256 screenB570600Rows00192_00256 :=
  screenB570600Block00192_00224.append screenB570600Block00224_00256

def screenB570600Rows00128_00256 : List CellEndpoint := screenB570600Rows00128_00192++screenB570600Rows00192_00256
theorem screenB570600Block00128_00256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00128 screenB570600Boundary00256 screenB570600Rows00128_00256 :=
  screenB570600Block00128_00192.append screenB570600Block00192_00256

def screenB570600Rows00000_00256 : List CellEndpoint := screenB570600Rows00000_00128++screenB570600Rows00128_00256
theorem screenB570600Block00000_00256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary00256 screenB570600Rows00000_00256 :=
  screenB570600Block00000_00128.append screenB570600Block00128_00256

def screenB570600Rows00256_00320 : List CellEndpoint := screenB570600Rows00256_00288++screenB570600Rows00288_00320
theorem screenB570600Block00256_00320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00256 screenB570600Boundary00320 screenB570600Rows00256_00320 :=
  screenB570600Block00256_00288.append screenB570600Block00288_00320

def screenB570600Rows00320_00384 : List CellEndpoint := screenB570600Rows00320_00352++screenB570600Rows00352_00384
theorem screenB570600Block00320_00384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00320 screenB570600Boundary00384 screenB570600Rows00320_00384 :=
  screenB570600Block00320_00352.append screenB570600Block00352_00384

def screenB570600Rows00256_00384 : List CellEndpoint := screenB570600Rows00256_00320++screenB570600Rows00320_00384
theorem screenB570600Block00256_00384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00256 screenB570600Boundary00384 screenB570600Rows00256_00384 :=
  screenB570600Block00256_00320.append screenB570600Block00320_00384

def screenB570600Rows00384_00448 : List CellEndpoint := screenB570600Rows00384_00416++screenB570600Rows00416_00448
theorem screenB570600Block00384_00448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00384 screenB570600Boundary00448 screenB570600Rows00384_00448 :=
  screenB570600Block00384_00416.append screenB570600Block00416_00448

def screenB570600Rows00448_00512 : List CellEndpoint := screenB570600Rows00448_00480++screenB570600Rows00480_00512
theorem screenB570600Block00448_00512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00448 screenB570600Boundary00512 screenB570600Rows00448_00512 :=
  screenB570600Block00448_00480.append screenB570600Block00480_00512

def screenB570600Rows00384_00512 : List CellEndpoint := screenB570600Rows00384_00448++screenB570600Rows00448_00512
theorem screenB570600Block00384_00512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00384 screenB570600Boundary00512 screenB570600Rows00384_00512 :=
  screenB570600Block00384_00448.append screenB570600Block00448_00512

def screenB570600Rows00256_00512 : List CellEndpoint := screenB570600Rows00256_00384++screenB570600Rows00384_00512
theorem screenB570600Block00256_00512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00256 screenB570600Boundary00512 screenB570600Rows00256_00512 :=
  screenB570600Block00256_00384.append screenB570600Block00384_00512

def screenB570600Rows00000_00512 : List CellEndpoint := screenB570600Rows00000_00256++screenB570600Rows00256_00512
theorem screenB570600Block00000_00512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary00512 screenB570600Rows00000_00512 :=
  screenB570600Block00000_00256.append screenB570600Block00256_00512

def screenB570600Rows00512_00576 : List CellEndpoint := screenB570600Rows00512_00544++screenB570600Rows00544_00576
theorem screenB570600Block00512_00576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00512 screenB570600Boundary00576 screenB570600Rows00512_00576 :=
  screenB570600Block00512_00544.append screenB570600Block00544_00576

def screenB570600Rows00576_00640 : List CellEndpoint := screenB570600Rows00576_00608++screenB570600Rows00608_00640
theorem screenB570600Block00576_00640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00576 screenB570600Boundary00640 screenB570600Rows00576_00640 :=
  screenB570600Block00576_00608.append screenB570600Block00608_00640

def screenB570600Rows00512_00640 : List CellEndpoint := screenB570600Rows00512_00576++screenB570600Rows00576_00640
theorem screenB570600Block00512_00640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00512 screenB570600Boundary00640 screenB570600Rows00512_00640 :=
  screenB570600Block00512_00576.append screenB570600Block00576_00640

def screenB570600Rows00640_00704 : List CellEndpoint := screenB570600Rows00640_00672++screenB570600Rows00672_00704
theorem screenB570600Block00640_00704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00640 screenB570600Boundary00704 screenB570600Rows00640_00704 :=
  screenB570600Block00640_00672.append screenB570600Block00672_00704

def screenB570600Rows00704_00768 : List CellEndpoint := screenB570600Rows00704_00736++screenB570600Rows00736_00768
theorem screenB570600Block00704_00768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00704 screenB570600Boundary00768 screenB570600Rows00704_00768 :=
  screenB570600Block00704_00736.append screenB570600Block00736_00768

def screenB570600Rows00640_00768 : List CellEndpoint := screenB570600Rows00640_00704++screenB570600Rows00704_00768
theorem screenB570600Block00640_00768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00640 screenB570600Boundary00768 screenB570600Rows00640_00768 :=
  screenB570600Block00640_00704.append screenB570600Block00704_00768

def screenB570600Rows00512_00768 : List CellEndpoint := screenB570600Rows00512_00640++screenB570600Rows00640_00768
theorem screenB570600Block00512_00768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00512 screenB570600Boundary00768 screenB570600Rows00512_00768 :=
  screenB570600Block00512_00640.append screenB570600Block00640_00768

def screenB570600Rows00768_00832 : List CellEndpoint := screenB570600Rows00768_00800++screenB570600Rows00800_00832
theorem screenB570600Block00768_00832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00768 screenB570600Boundary00832 screenB570600Rows00768_00832 :=
  screenB570600Block00768_00800.append screenB570600Block00800_00832

def screenB570600Rows00832_00896 : List CellEndpoint := screenB570600Rows00832_00864++screenB570600Rows00864_00896
theorem screenB570600Block00832_00896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00832 screenB570600Boundary00896 screenB570600Rows00832_00896 :=
  screenB570600Block00832_00864.append screenB570600Block00864_00896

def screenB570600Rows00768_00896 : List CellEndpoint := screenB570600Rows00768_00832++screenB570600Rows00832_00896
theorem screenB570600Block00768_00896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00768 screenB570600Boundary00896 screenB570600Rows00768_00896 :=
  screenB570600Block00768_00832.append screenB570600Block00832_00896

def screenB570600Rows00896_00960 : List CellEndpoint := screenB570600Rows00896_00928++screenB570600Rows00928_00960
theorem screenB570600Block00896_00960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00896 screenB570600Boundary00960 screenB570600Rows00896_00960 :=
  screenB570600Block00896_00928.append screenB570600Block00928_00960

def screenB570600Rows00960_01024 : List CellEndpoint := screenB570600Rows00960_00992++screenB570600Rows00992_01024
theorem screenB570600Block00960_01024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00960 screenB570600Boundary01024 screenB570600Rows00960_01024 :=
  screenB570600Block00960_00992.append screenB570600Block00992_01024

def screenB570600Rows00896_01024 : List CellEndpoint := screenB570600Rows00896_00960++screenB570600Rows00960_01024
theorem screenB570600Block00896_01024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00896 screenB570600Boundary01024 screenB570600Rows00896_01024 :=
  screenB570600Block00896_00960.append screenB570600Block00960_01024

def screenB570600Rows00768_01024 : List CellEndpoint := screenB570600Rows00768_00896++screenB570600Rows00896_01024
theorem screenB570600Block00768_01024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00768 screenB570600Boundary01024 screenB570600Rows00768_01024 :=
  screenB570600Block00768_00896.append screenB570600Block00896_01024

def screenB570600Rows00512_01024 : List CellEndpoint := screenB570600Rows00512_00768++screenB570600Rows00768_01024
theorem screenB570600Block00512_01024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00512 screenB570600Boundary01024 screenB570600Rows00512_01024 :=
  screenB570600Block00512_00768.append screenB570600Block00768_01024

def screenB570600Rows00000_01024 : List CellEndpoint := screenB570600Rows00000_00512++screenB570600Rows00512_01024
theorem screenB570600Block00000_01024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary01024 screenB570600Rows00000_01024 :=
  screenB570600Block00000_00512.append screenB570600Block00512_01024

end V8.RealModel.ScreenGrid
