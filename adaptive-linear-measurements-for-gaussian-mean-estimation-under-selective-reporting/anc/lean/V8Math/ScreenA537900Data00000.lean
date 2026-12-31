import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows00000_00032 : List CellEndpoint := [
  ⟨7046057,8000000⟩,
  ⟨6850439,7197445⟩,
  ⟨6733479,7005899⟩,
  ⟨6649298,6891477⟩,
  ⟨6583291,6809172⟩,
  ⟨6528885,6744667⟩,
  ⟨6482544,6691520⟩,
  ⟨6442144,6646266⟩,
  ⟨6406306,6606825⟩,
  ⟨6374085,6571848⟩,
  ⟨6344802,6540408⟩,
  ⟨6317956,6511841⟩,
  ⟨6293164,6485657⟩,
  ⟨6270126,6461480⟩,
  ⟨6248606,6439018⟩,
  ⟨6228411,6418039⟩,
  ⟨6209383,6398355⟩,
  ⟨6191392,6379812⟩,
  ⟨6174329,6362282⟩,
  ⟨6158099,6345657⟩,
  ⟨6142623,6329846⟩,
  ⟨6127832,6314772⟩,
  ⟨6113668,6300368⟩,
  ⟨6100076,6286574⟩,
  ⟨6087013,6273340⟩,
  ⟨6074437,6260622⟩,
  ⟨6062312,6248379⟩,
  ⟨6050606,6236576⟩,
  ⟨6039290,6225183⟩,
  ⟨6028339,6214170⟩,
  ⟨6017730,6203514⟩,
  ⟨6007440,6193190⟩
]

theorem screenA537900Block00000_00032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary00032 screenA537900Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 0 screenA537900Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00032_00064 : List CellEndpoint := [
  ⟨5997450,6183178⟩,
  ⟨5987744,6173460⟩,
  ⟨5978305,6164017⟩,
  ⟨5969118,6154836⟩,
  ⟨5960170,6145900⟩,
  ⟨5951448,6137197⟩,
  ⟨5942941,6128715⟩,
  ⟨5934638,6120443⟩,
  ⟨5926530,6112370⟩,
  ⟨5918607,6104487⟩,
  ⟨5910861,6096784⟩,
  ⟨5903283,6089253⟩,
  ⟨5895867,6081887⟩,
  ⟨5888605,6074678⟩,
  ⟨5881492,6067620⟩,
  ⟨5874520,6060706⟩,
  ⟨5867684,6053931⟩,
  ⟨5860979,6047288⟩,
  ⟨5854400,6040772⟩,
  ⟨5847941,6034379⟩,
  ⟨5841599,6028104⟩,
  ⟨5835370,6021943⟩,
  ⟨5829248,6015890⟩,
  ⟨5823231,6009944⟩,
  ⟨5817314,6004098⟩,
  ⟨5811495,5998352⟩,
  ⟨5805770,5992699⟩,
  ⟨5800136,5987139⟩,
  ⟨5794590,5981667⟩,
  ⟨5789130,5976281⟩,
  ⟨5783751,5970979⟩,
  ⟨5778453,5965756⟩
]

theorem screenA537900Block00032_00064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00032 screenA537900Boundary00064 screenA537900Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 32 screenA537900Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00064_00096 : List CellEndpoint := [
  ⟨5773233,5960612⟩,
  ⟨5768088,5955543⟩,
  ⟨5763016,5950548⟩,
  ⟨5758015,5945624⟩,
  ⟨5753083,5940769⟩,
  ⟨5748218,5935981⟩,
  ⟨5743419,5931258⟩,
  ⟨5738682,5926599⟩,
  ⟨5734008,5922002⟩,
  ⟨5729393,5917465⟩,
  ⟨5724837,5912986⟩,
  ⟨5720338,5908565⟩,
  ⟨5715895,5904198⟩,
  ⟨5711505,5899886⟩,
  ⟨5707169,5895627⟩,
  ⟨5702884,5891419⟩,
  ⟨5698649,5887261⟩,
  ⟨5694463,5883152⟩,
  ⟨5690325,5879091⟩,
  ⟨5686234,5875076⟩,
  ⟨5682188,5871107⟩,
  ⟨5678187,5867182⟩,
  ⟨5674230,5863301⟩,
  ⟨5670315,5859462⟩,
  ⟨5666442,5855665⟩,
  ⟨5662610,5851908⟩,
  ⟨5658818,5848191⟩,
  ⟨5655065,5844513⟩,
  ⟨5651350,5840874⟩,
  ⟨5647673,5837271⟩,
  ⟨5644032,5833704⟩,
  ⟨5640428,5830174⟩
]

theorem screenA537900Block00064_00096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00064 screenA537900Boundary00096 screenA537900Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 64 screenA537900Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00096_00128 : List CellEndpoint := [
  ⟨5636858,5826678⟩,
  ⟨5633323,5823217⟩,
  ⟨5629822,5819789⟩,
  ⟨5626354,5816394⟩,
  ⟨5622918,5813032⟩,
  ⟨5619515,5809701⟩,
  ⟨5616142,5806401⟩,
  ⟨5612801,5803132⟩,
  ⟨5609489,5799892⟩,
  ⟨5606207,5796682⟩,
  ⟨5602954,5793500⟩,
  ⟨5599730,5790347⟩,
  ⟨5596534,5787221⟩,
  ⟨5593365,5784123⟩,
  ⟨5590223,5781051⟩,
  ⟨5587107,5778006⟩,
  ⟨5584018,5774987⟩,
  ⟨5580954,5771992⟩,
  ⟨5577916,5769023⟩,
  ⟨5574902,5766079⟩,
  ⟨5571913,5763158⟩,
  ⟨5568947,5760261⟩,
  ⟨5566005,5757387⟩,
  ⟨5563087,5754537⟩,
  ⟨5560191,5751709⟩,
  ⟨5557317,5748903⟩,
  ⟨5554466,5746118⟩,
  ⟨5551636,5743356⟩,
  ⟨5548828,5740614⟩,
  ⟨5546040,5737893⟩,
  ⟨5543274,5735193⟩,
  ⟨5540528,5732513⟩
]

theorem screenA537900Block00096_00128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00096 screenA537900Boundary00128 screenA537900Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 96 screenA537900Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00128_00160 : List CellEndpoint := [
  ⟨5537802,5729852⟩,
  ⟨5535096,5727211⟩,
  ⟨5532409,5724590⟩,
  ⟨5529741,5721987⟩,
  ⟨5527093,5719403⟩,
  ⟨5524463,5716838⟩,
  ⟨5521851,5714291⟩,
  ⟨5519258,5711761⟩,
  ⟨5516682,5709249⟩,
  ⟨5514124,5706755⟩,
  ⟨5511584,5704277⟩,
  ⟨5509060,5701817⟩,
  ⟨5506554,5699373⟩,
  ⟨5504064,5696946⟩,
  ⟨5501590,5694534⟩,
  ⟨5499133,5692139⟩,
  ⟨5496691,5689760⟩,
  ⟨5494266,5687396⟩,
  ⟨5491856,5685047⟩,
  ⟨5489461,5682713⟩,
  ⟨5487082,5680395⟩,
  ⟨5484717,5678091⟩,
  ⟨5482367,5675802⟩,
  ⟨5480032,5673527⟩,
  ⟨5477711,5671266⟩,
  ⟨5475405,5669019⟩,
  ⟨5473112,5666786⟩,
  ⟨5470833,5664566⟩,
  ⟨5468568,5662360⟩,
  ⟨5466317,5660168⟩,
  ⟨5464078,5657988⟩,
  ⟨5461853,5655822⟩
]

theorem screenA537900Block00128_00160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00128 screenA537900Boundary00160 screenA537900Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 128 screenA537900Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00160_00192 : List CellEndpoint := [
  ⟨5459641,5653668⟩,
  ⟨5457442,5651527⟩,
  ⟨5455255,5649398⟩,
  ⟨5453082,5647282⟩,
  ⟨5450920,5645178⟩,
  ⟨5448771,5643086⟩,
  ⟨5446634,5641006⟩,
  ⟨5444508,5638937⟩,
  ⟨5442395,5636880⟩,
  ⟨5440293,5634835⟩,
  ⟨5438203,5632801⟩,
  ⟨5436125,5630779⟩,
  ⟨5434057,5628767⟩,
  ⟨5432001,5626767⟩,
  ⟨5429956,5624777⟩,
  ⟨5427922,5622798⟩,
  ⟨5425899,5620830⟩,
  ⟨5423886,5618872⟩,
  ⟨5421884,5616925⟩,
  ⟨5419892,5614988⟩,
  ⟨5417911,5613061⟩,
  ⟨5415940,5611144⟩,
  ⟨5413979,5609237⟩,
  ⟨5412028,5607340⟩,
  ⟨5410087,5605453⟩,
  ⟨5408156,5603575⟩,
  ⟨5406235,5601707⟩,
  ⟨5404323,5599848⟩,
  ⟨5402421,5597999⟩,
  ⟨5400528,5596158⟩,
  ⟨5398644,5594327⟩,
  ⟨5396770,5592505⟩
]

theorem screenA537900Block00160_00192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00160 screenA537900Boundary00192 screenA537900Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 160 screenA537900Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00192_00224 : List CellEndpoint := [
  ⟨5394905,5590692⟩,
  ⟨5393049,5588888⟩,
  ⟨5391201,5587093⟩,
  ⟨5389363,5585306⟩,
  ⟨5387533,5583528⟩,
  ⟨5385712,5581759⟩,
  ⟨5383900,5579997⟩,
  ⟨5382096,5578245⟩,
  ⟨5380301,5576500⟩,
  ⟨5378514,5574764⟩,
  ⟨5376735,5573036⟩,
  ⟨5374965,5571315⟩,
  ⟨5373202,5569603⟩,
  ⟨5371448,5567899⟩,
  ⟨5369701,5566202⟩,
  ⟨5367963,5564514⟩,
  ⟨5366232,5562832⟩,
  ⟨5364509,5561159⟩,
  ⟨5362794,5559493⟩,
  ⟨5361086,5557834⟩,
  ⟨5359386,5556183⟩,
  ⟨5357693,5554539⟩,
  ⟨5356007,5552902⟩,
  ⟨5354329,5551273⟩,
  ⟨5352659,5549651⟩,
  ⟨5350995,5548035⟩,
  ⟨5349339,5546427⟩,
  ⟨5347689,5544825⟩,
  ⟨5346047,5543231⟩,
  ⟨5344411,5541643⟩,
  ⟨5342783,5540062⟩,
  ⟨5341161,5538488⟩
]

theorem screenA537900Block00192_00224 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00192 screenA537900Boundary00224 screenA537900Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 192 screenA537900Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00224_00256 : List CellEndpoint := [
  ⟨5339546,5536920⟩,
  ⟨5337938,5535359⟩,
  ⟨5336336,5533804⟩,
  ⟨5334741,5532256⟩,
  ⟨5333153,5530714⟩,
  ⟨5331571,5529179⟩,
  ⟨5329995,5527650⟩,
  ⟨5328426,5526127⟩,
  ⟨5326863,5524610⟩,
  ⟨5325306,5523100⟩,
  ⟨5323756,5521595⟩,
  ⟨5322212,5520097⟩,
  ⟨5320674,5518604⟩,
  ⟨5319142,5517118⟩,
  ⟨5317615,5515637⟩,
  ⟨5316095,5514162⟩,
  ⟨5314581,5512693⟩,
  ⟨5313073,5511230⟩,
  ⟨5311570,5509772⟩,
  ⟨5310074,5508320⟩,
  ⟨5308583,5506874⟩,
  ⟨5307097,5505433⟩,
  ⟨5305618,5503998⟩,
  ⟨5304143,5502568⟩,
  ⟨5302675,5501144⟩,
  ⟨5301212,5499725⟩,
  ⟨5299754,5498311⟩,
  ⟨5298302,5496903⟩,
  ⟨5296855,5495499⟩,
  ⟨5295414,5494102⟩,
  ⟨5293978,5492709⟩,
  ⟨5292547,5491321⟩
]

theorem screenA537900Block00224_00256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00224 screenA537900Boundary00256 screenA537900Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 224 screenA537900Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00256_00288 : List CellEndpoint := [
  ⟨5291121,5489939⟩,
  ⟨5289701,5488562⟩,
  ⟨5288285,5487189⟩,
  ⟨5286875,5485822⟩,
  ⟨5285470,5484459⟩,
  ⟨5284070,5483102⟩,
  ⟨5282675,5481749⟩,
  ⟨5281284,5480402⟩,
  ⟨5279899,5479059⟩,
  ⟨5278519,5477720⟩,
  ⟨5277143,5476387⟩,
  ⟨5275772,5475058⟩,
  ⟨5274406,5473734⟩,
  ⟨5273045,5472414⟩,
  ⟨5271689,5471100⟩,
  ⟨5270337,5469789⟩,
  ⟨5268989,5468483⟩,
  ⟨5267647,5467182⟩,
  ⟨5266309,5465885⟩,
  ⟨5264975,5464593⟩,
  ⟨5263646,5463305⟩,
  ⟨5262322,5462021⟩,
  ⟨5261002,5460742⟩,
  ⟨5259686,5459467⟩,
  ⟨5258375,5458196⟩,
  ⟨5257068,5456930⟩,
  ⟨5255765,5455668⟩,
  ⟨5254467,5454410⟩,
  ⟨5253173,5453156⟩,
  ⟨5251883,5451906⟩,
  ⟨5250597,5450661⟩,
  ⟨5249316,5449419⟩
]

theorem screenA537900Block00256_00288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00256 screenA537900Boundary00288 screenA537900Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 256 screenA537900Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00288_00320 : List CellEndpoint := [
  ⟨5248038,5448182⟩,
  ⟨5246765,5446948⟩,
  ⟨5245496,5445719⟩,
  ⟨5244231,5444493⟩,
  ⟨5242970,5443272⟩,
  ⟨5241713,5442054⟩,
  ⟨5240460,5440841⟩,
  ⟨5239211,5439631⟩,
  ⟨5237966,5438425⟩,
  ⟨5236725,5437223⟩,
  ⟨5235487,5436024⟩,
  ⟨5234254,5434830⟩,
  ⟨5233024,5433639⟩,
  ⟨5231799,5432452⟩,
  ⟨5230577,5431268⟩,
  ⟨5229358,5430088⟩,
  ⟨5228144,5428912⟩,
  ⟨5226933,5427740⟩,
  ⟨5225726,5426571⟩,
  ⟨5224523,5425406⟩,
  ⟨5223323,5424244⟩,
  ⟨5222127,5423085⟩,
  ⟨5220934,5421931⟩,
  ⟨5219745,5420779⟩,
  ⟨5218559,5419632⟩,
  ⟨5217378,5418487⟩,
  ⟨5216199,5417346⟩,
  ⟨5215024,5416209⟩,
  ⟨5213853,5415075⟩,
  ⟨5212685,5413944⟩,
  ⟨5211520,5412817⟩,
  ⟨5210359,5411692⟩
]

theorem screenA537900Block00288_00320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00288 screenA537900Boundary00320 screenA537900Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 288 screenA537900Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00320_00352 : List CellEndpoint := [
  ⟨5209201,5410572⟩,
  ⟨5208047,5409454⟩,
  ⟨5206895,5408340⟩,
  ⟨5205748,5407229⟩,
  ⟨5204603,5406121⟩,
  ⟨5203462,5405016⟩,
  ⟨5202324,5403915⟩,
  ⟨5201189,5402817⟩,
  ⟨5200058,5401722⟩,
  ⟨5198930,5400630⟩,
  ⟨5197804,5399541⟩,
  ⟨5196682,5398455⟩,
  ⟨5195564,5397372⟩,
  ⟨5194448,5396293⟩,
  ⟨5193336,5395216⟩,
  ⟨5192226,5394142⟩,
  ⟨5191120,5393072⟩,
  ⟨5190016,5392004⟩,
  ⟨5188916,5390939⟩,
  ⟨5187819,5389878⟩,
  ⟨5186725,5388819⟩,
  ⟨5185633,5387763⟩,
  ⟨5184545,5386710⟩,
  ⟨5183460,5385660⟩,
  ⟨5182377,5384613⟩,
  ⟨5181298,5383568⟩,
  ⟨5180221,5382527⟩,
  ⟨5179148,5381488⟩,
  ⟨5178077,5380452⟩,
  ⟨5177009,5379419⟩,
  ⟨5175944,5378388⟩,
  ⟨5174882,5377361⟩
]

theorem screenA537900Block00320_00352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00320 screenA537900Boundary00352 screenA537900Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 320 screenA537900Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00352_00384 : List CellEndpoint := [
  ⟨5173822,5376336⟩,
  ⟨5172765,5375314⟩,
  ⟨5171712,5374294⟩,
  ⟨5170660,5373278⟩,
  ⟨5169612,5372264⟩,
  ⟨5168566,5371252⟩,
  ⟨5167523,5370243⟩,
  ⟨5166483,5369237⟩,
  ⟨5165446,5368234⟩,
  ⟨5164411,5367233⟩,
  ⟨5163379,5366235⟩,
  ⟨5162349,5365239⟩,
  ⟨5161322,5364246⟩,
  ⟨5160298,5363255⟩,
  ⟨5159276,5362267⟩,
  ⟨5158257,5361281⟩,
  ⟨5157241,5360298⟩,
  ⟨5156227,5359318⟩,
  ⟨5155215,5358340⟩,
  ⟨5154206,5357364⟩,
  ⟨5153200,5356391⟩,
  ⟨5152196,5355421⟩,
  ⟨5151195,5354452⟩,
  ⟨5150196,5353487⟩,
  ⟨5149200,5352523⟩,
  ⟨5148206,5351562⟩,
  ⟨5147214,5350604⟩,
  ⟨5146225,5349647⟩,
  ⟨5145239,5348693⟩,
  ⟨5144254,5347742⟩,
  ⟨5143273,5346793⟩,
  ⟨5142293,5345846⟩
]

theorem screenA537900Block00352_00384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00352 screenA537900Boundary00384 screenA537900Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 352 screenA537900Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00384_00416 : List CellEndpoint := [
  ⟨5141316,5344901⟩,
  ⟨5140342,5343959⟩,
  ⟨5139369,5343019⟩,
  ⟨5138399,5342081⟩,
  ⟨5137432,5341146⟩,
  ⟨5136466,5340213⟩,
  ⟨5135503,5339282⟩,
  ⟨5134542,5338353⟩,
  ⟨5133584,5337427⟩,
  ⟨5132628,5336502⟩,
  ⟨5131674,5335580⟩,
  ⟨5130722,5334660⟩,
  ⟨5129773,5333743⟩,
  ⟨5128825,5332827⟩,
  ⟨5127880,5331914⟩,
  ⟨5126937,5331002⟩,
  ⟨5125997,5330093⟩,
  ⟨5125058,5329186⟩,
  ⟨5124122,5328281⟩,
  ⟨5123188,5327379⟩,
  ⟨5122256,5326478⟩,
  ⟨5121326,5325579⟩,
  ⟨5120398,5324683⟩,
  ⟨5119473,5323789⟩,
  ⟨5118549,5322896⟩,
  ⟨5117628,5322006⟩,
  ⟨5116709,5321117⟩,
  ⟨5115792,5320231⟩,
  ⟨5114876,5319347⟩,
  ⟨5113963,5318465⟩,
  ⟨5113052,5317584⟩,
  ⟨5112143,5316706⟩
]

theorem screenA537900Block00384_00416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00384 screenA537900Boundary00416 screenA537900Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 384 screenA537900Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00416_00448 : List CellEndpoint := [
  ⟨5111236,5315830⟩,
  ⟨5110332,5314955⟩,
  ⟨5109429,5314083⟩,
  ⟨5108528,5313213⟩,
  ⟨5107629,5312344⟩,
  ⟨5106732,5311478⟩,
  ⟨5105837,5310613⟩,
  ⟨5104944,5309750⟩,
  ⟨5104053,5308890⟩,
  ⟨5103164,5308031⟩,
  ⟨5102277,5307174⟩,
  ⟨5101391,5306318⟩,
  ⟨5100508,5305465⟩,
  ⟨5099627,5304614⟩,
  ⟨5098747,5303764⟩,
  ⟨5097870,5302917⟩,
  ⟨5096994,5302071⟩,
  ⟨5096120,5301227⟩,
  ⟨5095248,5300384⟩,
  ⟨5094378,5299544⟩,
  ⟨5093510,5298705⟩,
  ⟨5092644,5297869⟩,
  ⟨5091779,5297034⟩,
  ⟨5090917,5296200⟩,
  ⟨5090056,5295369⟩,
  ⟨5089197,5294539⟩,
  ⟨5088339,5293711⟩,
  ⟨5087484,5292885⟩,
  ⟨5086630,5292061⟩,
  ⟨5085778,5291238⟩,
  ⟨5084928,5290417⟩,
  ⟨5084080,5289598⟩
]

theorem screenA537900Block00416_00448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00416 screenA537900Boundary00448 screenA537900Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 416 screenA537900Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00448_00480 : List CellEndpoint := [
  ⟨5083233,5288780⟩,
  ⟨5082389,5287964⟩,
  ⟨5081545,5287150⟩,
  ⟨5080704,5286338⟩,
  ⟨5079865,5285527⟩,
  ⟨5079027,5284718⟩,
  ⟨5078190,5283910⟩,
  ⟨5077356,5283105⟩,
  ⟨5076523,5282300⟩,
  ⟨5075692,5281498⟩,
  ⟨5074863,5280697⟩,
  ⟨5074035,5279898⟩,
  ⟨5073209,5279100⟩,
  ⟨5072385,5278304⟩,
  ⟨5071562,5277510⟩,
  ⟨5070741,5276717⟩,
  ⟨5069921,5275926⟩,
  ⟨5069104,5275137⟩,
  ⟨5068287,5274349⟩,
  ⟨5067473,5273562⟩,
  ⟨5066660,5272778⟩,
  ⟨5065849,5271994⟩,
  ⟨5065039,5271213⟩,
  ⟨5064231,5270433⟩,
  ⟨5063424,5269654⟩,
  ⟨5062619,5268877⟩,
  ⟨5061816,5268101⟩,
  ⟨5061014,5267327⟩,
  ⟨5060214,5266555⟩,
  ⟨5059415,5265784⟩,
  ⟨5058618,5265015⟩,
  ⟨5057823,5264247⟩
]

theorem screenA537900Block00448_00480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00448 screenA537900Boundary00480 screenA537900Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 448 screenA537900Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00480_00512 : List CellEndpoint := [
  ⟨5057029,5263480⟩,
  ⟨5056236,5262715⟩,
  ⟨5055445,5261952⟩,
  ⟨5054656,5261190⟩,
  ⟨5053868,5260429⟩,
  ⟨5053082,5259670⟩,
  ⟨5052297,5258913⟩,
  ⟨5051513,5258157⟩,
  ⟨5050731,5257402⟩,
  ⟨5049951,5256649⟩,
  ⟨5049172,5255897⟩,
  ⟨5048394,5255147⟩,
  ⟨5047618,5254398⟩,
  ⟨5046844,5253650⟩,
  ⟨5046071,5252904⟩,
  ⟨5045299,5252159⟩,
  ⟨5044529,5251416⟩,
  ⟨5043760,5250674⟩,
  ⟨5042993,5249934⟩,
  ⟨5042227,5249194⟩,
  ⟨5041462,5248457⟩,
  ⟨5040699,5247720⟩,
  ⟨5039937,5246985⟩,
  ⟨5039177,5246252⟩,
  ⟨5038418,5245520⟩,
  ⟨5037661,5244789⟩,
  ⟨5036905,5244059⟩,
  ⟨5036150,5243331⟩,
  ⟨5035397,5242604⟩,
  ⟨5034645,5241879⟩,
  ⟨5033894,5241154⟩,
  ⟨5033145,5240432⟩
]

theorem screenA537900Block00480_00512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00480 screenA537900Boundary00512 screenA537900Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 480 screenA537900Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00000_00064 : List CellEndpoint := screenA537900Rows00000_00032++screenA537900Rows00032_00064
theorem screenA537900Block00000_00064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary00064 screenA537900Rows00000_00064 :=
  screenA537900Block00000_00032.append screenA537900Block00032_00064

def screenA537900Rows00064_00128 : List CellEndpoint := screenA537900Rows00064_00096++screenA537900Rows00096_00128
theorem screenA537900Block00064_00128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00064 screenA537900Boundary00128 screenA537900Rows00064_00128 :=
  screenA537900Block00064_00096.append screenA537900Block00096_00128

def screenA537900Rows00000_00128 : List CellEndpoint := screenA537900Rows00000_00064++screenA537900Rows00064_00128
theorem screenA537900Block00000_00128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary00128 screenA537900Rows00000_00128 :=
  screenA537900Block00000_00064.append screenA537900Block00064_00128

def screenA537900Rows00128_00192 : List CellEndpoint := screenA537900Rows00128_00160++screenA537900Rows00160_00192
theorem screenA537900Block00128_00192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00128 screenA537900Boundary00192 screenA537900Rows00128_00192 :=
  screenA537900Block00128_00160.append screenA537900Block00160_00192

def screenA537900Rows00192_00256 : List CellEndpoint := screenA537900Rows00192_00224++screenA537900Rows00224_00256
theorem screenA537900Block00192_00256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00192 screenA537900Boundary00256 screenA537900Rows00192_00256 :=
  screenA537900Block00192_00224.append screenA537900Block00224_00256

def screenA537900Rows00128_00256 : List CellEndpoint := screenA537900Rows00128_00192++screenA537900Rows00192_00256
theorem screenA537900Block00128_00256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00128 screenA537900Boundary00256 screenA537900Rows00128_00256 :=
  screenA537900Block00128_00192.append screenA537900Block00192_00256

def screenA537900Rows00000_00256 : List CellEndpoint := screenA537900Rows00000_00128++screenA537900Rows00128_00256
theorem screenA537900Block00000_00256 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary00256 screenA537900Rows00000_00256 :=
  screenA537900Block00000_00128.append screenA537900Block00128_00256

def screenA537900Rows00256_00320 : List CellEndpoint := screenA537900Rows00256_00288++screenA537900Rows00288_00320
theorem screenA537900Block00256_00320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00256 screenA537900Boundary00320 screenA537900Rows00256_00320 :=
  screenA537900Block00256_00288.append screenA537900Block00288_00320

def screenA537900Rows00320_00384 : List CellEndpoint := screenA537900Rows00320_00352++screenA537900Rows00352_00384
theorem screenA537900Block00320_00384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00320 screenA537900Boundary00384 screenA537900Rows00320_00384 :=
  screenA537900Block00320_00352.append screenA537900Block00352_00384

def screenA537900Rows00256_00384 : List CellEndpoint := screenA537900Rows00256_00320++screenA537900Rows00320_00384
theorem screenA537900Block00256_00384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00256 screenA537900Boundary00384 screenA537900Rows00256_00384 :=
  screenA537900Block00256_00320.append screenA537900Block00320_00384

def screenA537900Rows00384_00448 : List CellEndpoint := screenA537900Rows00384_00416++screenA537900Rows00416_00448
theorem screenA537900Block00384_00448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00384 screenA537900Boundary00448 screenA537900Rows00384_00448 :=
  screenA537900Block00384_00416.append screenA537900Block00416_00448

def screenA537900Rows00448_00512 : List CellEndpoint := screenA537900Rows00448_00480++screenA537900Rows00480_00512
theorem screenA537900Block00448_00512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00448 screenA537900Boundary00512 screenA537900Rows00448_00512 :=
  screenA537900Block00448_00480.append screenA537900Block00480_00512

def screenA537900Rows00384_00512 : List CellEndpoint := screenA537900Rows00384_00448++screenA537900Rows00448_00512
theorem screenA537900Block00384_00512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00384 screenA537900Boundary00512 screenA537900Rows00384_00512 :=
  screenA537900Block00384_00448.append screenA537900Block00448_00512

def screenA537900Rows00256_00512 : List CellEndpoint := screenA537900Rows00256_00384++screenA537900Rows00384_00512
theorem screenA537900Block00256_00512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00256 screenA537900Boundary00512 screenA537900Rows00256_00512 :=
  screenA537900Block00256_00384.append screenA537900Block00384_00512

def screenA537900Rows00000_00512 : List CellEndpoint := screenA537900Rows00000_00256++screenA537900Rows00256_00512
theorem screenA537900Block00000_00512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary00512 screenA537900Rows00000_00512 :=
  screenA537900Block00000_00256.append screenA537900Block00256_00512

end V8.RealModel.ScreenGrid
