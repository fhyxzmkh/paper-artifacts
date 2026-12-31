import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows00000_00032 : List CellEndpoint := [
  ⟨6955180,8000000⟩,
  ⟨6757034,7108433⟩,
  ⟨6638495,6914514⟩,
  ⟨6553144,6798613⟩,
  ⟨6486200,6715216⟩,
  ⟨6431008,6649836⟩,
  ⟨6383988,6595956⟩,
  ⟨6342987,6550070⟩,
  ⟨6306611,6510071⟩,
  ⟨6273901,6474593⟩,
  ⟨6244170,6442698⟩,
  ⟨6216910,6413716⟩,
  ⟨6191731,6387147⟩,
  ⟨6168332,6362612⟩,
  ⟨6146472,6339815⟩,
  ⟨6125956,6318521⟩,
  ⟨6106624,6298540⟩,
  ⟨6088344,6279716⟩,
  ⟨6071005,6261918⟩,
  ⟨6054511,6245038⟩,
  ⟨6038782,6228983⟩,
  ⟨6023749,6213676⟩,
  ⟨6009351,6199047⟩,
  ⟨5995535,6185038⟩,
  ⟨5982254,6171596⟩,
  ⟨5969468,6158678⟩,
  ⟨5957140,6146241⟩,
  ⟨5945238,6134251⟩,
  ⟨5933731,6122677⟩,
  ⟨5922595,6111488⟩,
  ⟨5911805,6100660⟩,
  ⟨5901339,6090171⟩
]

theorem screenA294200Block00000_00032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary00032 screenA294200Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 0 screenA294200Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00032_00064 : List CellEndpoint := [
  ⟨5891179,6079997⟩,
  ⟨5881306,6070121⟩,
  ⟨5871704,6060526⟩,
  ⟨5862359,6051195⟩,
  ⟨5853256,6042113⟩,
  ⟨5844383,6033268⟩,
  ⟨5835728,6024647⟩,
  ⟨5827280,6016238⟩,
  ⟨5819030,6008032⟩,
  ⟨5810968,6000018⟩,
  ⟨5803086,5992188⟩,
  ⟨5795374,5984532⟩,
  ⟨5787827,5977043⟩,
  ⟨5780437,5969714⟩,
  ⟨5773197,5962538⟩,
  ⟨5766101,5955508⟩,
  ⟨5759143,5948618⟩,
  ⟨5752318,5941863⟩,
  ⟨5745621,5935238⟩,
  ⟨5739046,5928737⟩,
  ⟨5732590,5922355⟩,
  ⟨5726248,5916089⟩,
  ⟨5720016,5909934⟩,
  ⟨5713890,5903886⟩,
  ⟨5707866,5897941⟩,
  ⟨5701942,5892096⟩,
  ⟨5696112,5886347⟩,
  ⟨5690375,5880691⟩,
  ⟨5684728,5875125⟩,
  ⟨5679168,5869646⟩,
  ⟨5673691,5864252⟩,
  ⟨5668296,5858939⟩
]

theorem screenA294200Block00032_00064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00032 screenA294200Boundary00064 screenA294200Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 32 screenA294200Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00064_00096 : List CellEndpoint := [
  ⟨5662979,5853706⟩,
  ⟨5657739,5848549⟩,
  ⟨5652574,5843467⟩,
  ⟨5647480,5838457⟩,
  ⟨5642457,5833518⟩,
  ⟨5637502,5828646⟩,
  ⟨5632613,5823841⟩,
  ⟨5627788,5819101⟩,
  ⟨5623027,5814423⟩,
  ⟨5618326,5809806⟩,
  ⟨5613685,5805248⟩,
  ⟨5609101,5800749⟩,
  ⟨5604575,5796306⟩,
  ⟨5600103,5791917⟩,
  ⟨5595684,5787582⟩,
  ⟨5591319,5783300⟩,
  ⟨5587004,5779068⟩,
  ⟨5582739,5774886⟩,
  ⟨5578523,5770753⟩,
  ⟨5574354,5766667⟩,
  ⟨5570232,5762627⟩,
  ⟨5566155,5758632⟩,
  ⟨5562122,5754681⟩,
  ⟨5558133,5750774⟩,
  ⟨5554186,5746909⟩,
  ⟨5550281,5743085⟩,
  ⟨5546416,5739301⟩,
  ⟨5542592,5735557⟩,
  ⟨5538806,5731852⟩,
  ⟨5535058,5728184⟩,
  ⟨5531347,5724553⟩,
  ⟨5527673,5720959⟩
]

theorem screenA294200Block00064_00096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00064 screenA294200Boundary00096 screenA294200Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 64 screenA294200Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00096_00128 : List CellEndpoint := [
  ⟨5524035,5717400⟩,
  ⟨5520431,5713876⟩,
  ⟨5516863,5710386⟩,
  ⟨5513328,5706930⟩,
  ⟨5509826,5703506⟩,
  ⟨5506356,5700114⟩,
  ⟨5502918,5696754⟩,
  ⟨5499512,5693425⟩,
  ⟨5496136,5690127⟩,
  ⟨5492790,5686858⟩,
  ⟨5489474,5683618⟩,
  ⟨5486187,5680407⟩,
  ⟨5482928,5677224⟩,
  ⟨5479697,5674069⟩,
  ⟨5476493,5670941⟩,
  ⟨5473317,5667840⟩,
  ⟨5470167,5664765⟩,
  ⟨5467043,5661716⟩,
  ⟨5463945,5658692⟩,
  ⟨5460872,5655693⟩,
  ⟨5457824,5652718⟩,
  ⟨5454800,5649768⟩,
  ⟨5451800,5646841⟩,
  ⟨5448824,5643937⟩,
  ⟨5445870,5641057⟩,
  ⟨5442940,5638198⟩,
  ⟨5440032,5635363⟩,
  ⟨5437146,5632548⟩,
  ⟨5434282,5629756⟩,
  ⟨5431440,5626984⟩,
  ⟨5428618,5624234⟩,
  ⟨5425817,5621503⟩
]

theorem screenA294200Block00096_00128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00096 screenA294200Boundary00128 screenA294200Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 96 screenA294200Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00128_00160 : List CellEndpoint := [
  ⟨5423037,5618793⟩,
  ⟨5420277,5616103⟩,
  ⟨5417536,5613433⟩,
  ⟨5414815,5610781⟩,
  ⟨5412114,5608149⟩,
  ⟨5409431,5605535⟩,
  ⟨5406767,5602940⟩,
  ⟨5404122,5600363⟩,
  ⟨5401495,5597804⟩,
  ⟨5398885,5595263⟩,
  ⟨5396294,5592739⟩,
  ⟨5393720,5590232⟩,
  ⟨5391163,5587742⟩,
  ⟨5388622,5585269⟩,
  ⟨5386099,5582812⟩,
  ⟨5383592,5580371⟩,
  ⟨5381101,5577947⟩,
  ⟨5378627,5575538⟩,
  ⟨5376168,5573145⟩,
  ⟨5373725,5570767⟩,
  ⟨5371297,5568404⟩,
  ⟨5368884,5566057⟩,
  ⟨5366487,5563724⟩,
  ⟨5364104,5561405⟩,
  ⟨5361736,5559102⟩,
  ⟨5359383,5556812⟩,
  ⟨5357043,5554536⟩,
  ⟨5354718,5552274⟩,
  ⟨5352407,5550026⟩,
  ⟨5350109,5547792⟩,
  ⟨5347825,5545570⟩,
  ⟨5345555,5543362⟩
]

theorem screenA294200Block00128_00160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00128 screenA294200Boundary00160 screenA294200Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 128 screenA294200Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00160_00192 : List CellEndpoint := [
  ⟨5343297,5541167⟩,
  ⟨5341053,5538985⟩,
  ⟨5338822,5536816⟩,
  ⟨5336603,5534659⟩,
  ⟨5334397,5532514⟩,
  ⟨5332204,5530382⟩,
  ⟨5330023,5528262⟩,
  ⟨5327854,5526154⟩,
  ⟨5325697,5524057⟩,
  ⟨5323552,5521973⟩,
  ⟨5321419,5519900⟩,
  ⟨5319297,5517838⟩,
  ⟨5317187,5515788⟩,
  ⟨5315089,5513748⟩,
  ⟨5313001,5511720⟩,
  ⟨5310925,5509703⟩,
  ⟨5308860,5507697⟩,
  ⟨5306806,5505701⟩,
  ⟨5304762,5503716⟩,
  ⟨5302729,5501741⟩,
  ⟨5300707,5499777⟩,
  ⟨5298695,5497823⟩,
  ⟨5296693,5495879⟩,
  ⟨5294702,5493945⟩,
  ⟨5292720,5492021⟩,
  ⟨5290749,5490106⟩,
  ⟨5288787,5488202⟩,
  ⟨5286836,5486307⟩,
  ⟨5284894,5484421⟩,
  ⟨5282961,5482545⟩,
  ⟨5281038,5480678⟩,
  ⟨5279125,5478821⟩
]

theorem screenA294200Block00160_00192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00160 screenA294200Boundary00192 screenA294200Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 160 screenA294200Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00192_00224 : List CellEndpoint := [
  ⟨5277220,5476972⟩,
  ⟨5275325,5475133⟩,
  ⟨5273439,5473302⟩,
  ⟨5271563,5471480⟩,
  ⟨5269695,5469667⟩,
  ⟨5267835,5467863⟩,
  ⟨5265985,5466067⟩,
  ⟨5264143,5464280⟩,
  ⟨5262310,5462501⟩,
  ⟨5260485,5460731⟩,
  ⟨5258669,5458969⟩,
  ⟨5256861,5457215⟩,
  ⟨5255062,5455469⟩,
  ⟨5253270,5453731⟩,
  ⟨5251487,5452001⟩,
  ⟨5249712,5450279⟩,
  ⟨5247944,5448564⟩,
  ⟨5246185,5446858⟩,
  ⟨5244433,5445159⟩,
  ⟨5242689,5443467⟩,
  ⟨5240953,5441783⟩,
  ⟨5239224,5440107⟩,
  ⟨5237503,5438438⟩,
  ⟨5235789,5436776⟩,
  ⟨5234083,5435121⟩,
  ⟨5232384,5433474⟩,
  ⟨5230692,5431834⟩,
  ⟨5229008,5430200⟩,
  ⟨5227331,5428574⟩,
  ⟨5225660,5426955⟩,
  ⟨5223997,5425342⟩,
  ⟨5222341,5423736⟩
]

theorem screenA294200Block00192_00224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00192 screenA294200Boundary00224 screenA294200Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 192 screenA294200Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00224_00256 : List CellEndpoint := [
  ⟨5220691,5422138⟩,
  ⟨5219049,5420545⟩,
  ⟨5217413,5418960⟩,
  ⟨5215784,5417381⟩,
  ⟨5214161,5415808⟩,
  ⟨5212545,5414242⟩,
  ⟨5210936,5412682⟩,
  ⟨5209333,5411129⟩,
  ⟨5207737,5409582⟩,
  ⟨5206147,5408041⟩,
  ⟨5204563,5406506⟩,
  ⟨5202986,5404978⟩,
  ⟨5201414,5403455⟩,
  ⟨5199849,5401939⟩,
  ⟨5198290,5400428⟩,
  ⟨5196738,5398924⟩,
  ⟨5195191,5397425⟩,
  ⟨5193650,5395933⟩,
  ⟨5192115,5394446⟩,
  ⟨5190586,5392965⟩,
  ⟨5189063,5391489⟩,
  ⟨5187546,5390019⟩,
  ⟨5186034,5388555⟩,
  ⟨5184528,5387096⟩,
  ⟨5183028,5385643⟩,
  ⟨5181533,5384196⟩,
  ⟨5180044,5382753⟩,
  ⟨5178560,5381317⟩,
  ⟨5177082,5379885⟩,
  ⟨5175609,5378459⟩,
  ⟨5174142,5377038⟩,
  ⟨5172680,5375623⟩
]

theorem screenA294200Block00224_00256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00224 screenA294200Boundary00256 screenA294200Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 224 screenA294200Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00256_00288 : List CellEndpoint := [
  ⟨5171224,5374212⟩,
  ⟨5169772,5372807⟩,
  ⟨5168326,5371407⟩,
  ⟨5166885,5370012⟩,
  ⟨5165449,5368621⟩,
  ⟨5164019,5367236⟩,
  ⟨5162593,5365856⟩,
  ⟨5161173,5364481⟩,
  ⟨5159757,5363111⟩,
  ⟨5158347,5361745⟩,
  ⟨5156941,5360385⟩,
  ⟨5155540,5359029⟩,
  ⟨5154144,5357678⟩,
  ⟨5152753,5356331⟩,
  ⟨5151367,5354990⟩,
  ⟨5149986,5353653⟩,
  ⟨5148609,5352320⟩,
  ⟨5147237,5350992⟩,
  ⟨5145870,5349669⟩,
  ⟨5144507,5348350⟩,
  ⟨5143149,5347036⟩,
  ⟨5141795,5345726⟩,
  ⟨5140446,5344421⟩,
  ⟨5139101,5343120⟩,
  ⟨5137761,5341823⟩,
  ⟨5136426,5340531⟩,
  ⟨5135094,5339243⟩,
  ⟨5133767,5337959⟩,
  ⟨5132445,5336679⟩,
  ⟨5131127,5335404⟩,
  ⟨5129813,5334133⟩,
  ⟨5128503,5332866⟩
]

theorem screenA294200Block00256_00288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00256 screenA294200Boundary00288 screenA294200Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 256 screenA294200Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00288_00320 : List CellEndpoint := [
  ⟨5127197,5331603⟩,
  ⟨5125896,5330344⟩,
  ⟨5124599,5329089⟩,
  ⟨5123306,5327839⟩,
  ⟨5122017,5326592⟩,
  ⟨5120733,5325349⟩,
  ⟨5119452,5324111⟩,
  ⟨5118175,5322876⟩,
  ⟨5116903,5321645⟩,
  ⟨5115634,5320418⟩,
  ⟨5114369,5319195⟩,
  ⟨5113108,5317976⟩,
  ⟨5111852,5316760⟩,
  ⟨5110599,5315548⟩,
  ⟨5109349,5314341⟩,
  ⟨5108104,5313136⟩,
  ⟨5106863,5311936⟩,
  ⟨5105625,5310739⟩,
  ⟨5104391,5309546⟩,
  ⟨5103161,5308356⟩,
  ⟨5101934,5307171⟩,
  ⟨5100711,5305988⟩,
  ⟨5099492,5304810⟩,
  ⟨5098277,5303635⟩,
  ⟨5097065,5302463⟩,
  ⟨5095857,5301295⟩,
  ⟨5094652,5300130⟩,
  ⟨5093451,5298969⟩,
  ⟨5092253,5297811⟩,
  ⟨5091059,5296657⟩,
  ⟨5089868,5295506⟩,
  ⟨5088681,5294359⟩
]

theorem screenA294200Block00288_00320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00288 screenA294200Boundary00320 screenA294200Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 288 screenA294200Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00320_00352 : List CellEndpoint := [
  ⟨5087497,5293214⟩,
  ⟨5086317,5292074⟩,
  ⟨5085140,5290936⟩,
  ⟨5083967,5289802⟩,
  ⟨5082797,5288671⟩,
  ⟨5081630,5287543⟩,
  ⟨5080466,5286419⟩,
  ⟨5079306,5285298⟩,
  ⟨5078149,5284180⟩,
  ⟨5076996,5283065⟩,
  ⟨5075845,5281953⟩,
  ⟨5074698,5280845⟩,
  ⟨5073554,5279739⟩,
  ⟨5072414,5278637⟩,
  ⟨5071276,5277538⟩,
  ⟨5070142,5276442⟩,
  ⟨5069010,5275349⟩,
  ⟨5067882,5274259⟩,
  ⟨5066757,5273172⟩,
  ⟨5065635,5272088⟩,
  ⟨5064516,5271007⟩,
  ⟨5063400,5269929⟩,
  ⟨5062288,5268854⟩,
  ⟨5061178,5267782⟩,
  ⟨5060071,5266712⟩,
  ⟨5058967,5265646⟩,
  ⟨5057866,5264583⟩,
  ⟨5056768,5263522⟩,
  ⟨5055673,5262464⟩,
  ⟨5054581,5261409⟩,
  ⟨5053492,5260357⟩,
  ⟨5052406,5259308⟩
]

theorem screenA294200Block00320_00352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00320 screenA294200Boundary00352 screenA294200Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 320 screenA294200Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00352_00384 : List CellEndpoint := [
  ⟨5051322,5258261⟩,
  ⟨5050241,5257218⟩,
  ⟨5049164,5256177⟩,
  ⟨5048089,5255139⟩,
  ⟨5047017,5254103⟩,
  ⟨5045947,5253070⟩,
  ⟨5044881,5252040⟩,
  ⟨5043817,5251013⟩,
  ⟨5042756,5249988⟩,
  ⟨5041697,5248966⟩,
  ⟨5040642,5247947⟩,
  ⟨5039589,5246930⟩,
  ⟨5038538,5245916⟩,
  ⟨5037491,5244904⟩,
  ⟨5036446,5243895⟩,
  ⟨5035403,5242889⟩,
  ⟨5034364,5241885⟩,
  ⟨5033327,5240884⟩,
  ⟨5032292,5239885⟩,
  ⟨5031260,5238889⟩,
  ⟨5030231,5237895⟩,
  ⟨5029204,5236904⟩,
  ⟨5028180,5235915⟩,
  ⟨5027158,5234929⟩,
  ⟨5026139,5233945⟩,
  ⟨5025123,5232963⟩,
  ⟨5024109,5231984⟩,
  ⟨5023097,5231008⟩,
  ⟨5022088,5230033⟩,
  ⟨5021081,5229062⟩,
  ⟨5020077,5228092⟩,
  ⟨5019075,5227125⟩
]

theorem screenA294200Block00352_00384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00352 screenA294200Boundary00384 screenA294200Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 352 screenA294200Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00384_00416 : List CellEndpoint := [
  ⟨5018075,5226160⟩,
  ⟨5017078,5225198⟩,
  ⟨5016084,5224238⟩,
  ⟨5015091,5223280⟩,
  ⟨5014102,5222325⟩,
  ⟨5013114,5221372⟩,
  ⟨5012129,5220421⟩,
  ⟨5011146,5219473⟩,
  ⟨5010165,5218526⟩,
  ⟨5009187,5217582⟩,
  ⟨5008211,5216641⟩,
  ⟨5007238,5215701⟩,
  ⟨5006266,5214764⟩,
  ⟨5005297,5213828⟩,
  ⟨5004331,5212896⟩,
  ⟨5003366,5211965⟩,
  ⟨5002404,5211036⟩,
  ⟨5001444,5210110⟩,
  ⟨5000486,5209186⟩,
  ⟨4999530,5208263⟩,
  ⟨4998577,5207343⟩,
  ⟨4997625,5206426⟩,
  ⟨4996676,5205510⟩,
  ⟨4995729,5204596⟩,
  ⟨4994784,5203685⟩,
  ⟨4993842,5202775⟩,
  ⟨4992901,5201868⟩,
  ⟨4991963,5200962⟩,
  ⟨4991026,5200059⟩,
  ⟨4990092,5199158⟩,
  ⟨4989160,5198259⟩,
  ⟨4988230,5197362⟩
]

theorem screenA294200Block00384_00416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00384 screenA294200Boundary00416 screenA294200Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 384 screenA294200Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00416_00448 : List CellEndpoint := [
  ⟨4987302,5196466⟩,
  ⟨4986376,5195573⟩,
  ⟨4985452,5194682⟩,
  ⟨4984530,5193793⟩,
  ⟨4983611,5192906⟩,
  ⟨4982693,5192020⟩,
  ⟨4981777,5191137⟩,
  ⟨4980864,5190256⟩,
  ⟨4979952,5189376⟩,
  ⟨4979042,5188499⟩,
  ⟨4978134,5187623⟩,
  ⟨4977228,5186750⟩,
  ⟨4976325,5185878⟩,
  ⟨4975423,5185008⟩,
  ⟨4974523,5184140⟩,
  ⟨4973625,5183274⟩,
  ⟨4972729,5182410⟩,
  ⟨4971835,5181548⟩,
  ⟨4970942,5180687⟩,
  ⟨4970052,5179829⟩,
  ⟨4969163,5178972⟩,
  ⟨4968277,5178117⟩,
  ⟨4967392,5177264⟩,
  ⟨4966509,5176413⟩,
  ⟨4965628,5175563⟩,
  ⟨4964749,5174716⟩,
  ⟨4963872,5173870⟩,
  ⟨4962997,5173026⟩,
  ⟨4962123,5172183⟩,
  ⟨4961251,5171343⟩,
  ⟨4960381,5170504⟩,
  ⟨4959513,5169667⟩
]

theorem screenA294200Block00416_00448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00416 screenA294200Boundary00448 screenA294200Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 416 screenA294200Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00448_00480 : List CellEndpoint := [
  ⟨4958646,5168831⟩,
  ⟨4957782,5167998⟩,
  ⟨4956919,5167166⟩,
  ⟨4956058,5166336⟩,
  ⟨4955199,5165507⟩,
  ⟨4954341,5164681⟩,
  ⟨4953485,5163856⟩,
  ⟨4952631,5163032⟩,
  ⟨4951779,5162211⟩,
  ⟨4950928,5161391⟩,
  ⟨4950079,5160572⟩,
  ⟨4949232,5159756⟩,
  ⟨4948387,5158941⟩,
  ⟨4947543,5158128⟩,
  ⟨4946701,5157316⟩,
  ⟨4945861,5156506⟩,
  ⟨4945022,5155697⟩,
  ⟨4944185,5154891⟩,
  ⟨4943350,5154085⟩,
  ⟨4942516,5153282⟩,
  ⟨4941684,5152480⟩,
  ⟨4940853,5151680⟩,
  ⟨4940025,5150881⟩,
  ⟨4939197,5150084⟩,
  ⟨4938372,5149288⟩,
  ⟨4937548,5148494⟩,
  ⟨4936726,5147701⟩,
  ⟨4935905,5146911⟩,
  ⟨4935086,5146121⟩,
  ⟨4934268,5145333⟩,
  ⟨4933452,5144547⟩,
  ⟨4932638,5143762⟩
]

theorem screenA294200Block00448_00480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00448 screenA294200Boundary00480 screenA294200Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 448 screenA294200Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00480_00512 : List CellEndpoint := [
  ⟨4931825,5142979⟩,
  ⟨4931014,5142197⟩,
  ⟨4930204,5141417⟩,
  ⟨4929396,5140638⟩,
  ⟨4928590,5139861⟩,
  ⟨4927784,5139085⟩,
  ⟨4926981,5138311⟩,
  ⟨4926179,5137538⟩,
  ⟨4925379,5136767⟩,
  ⟨4924580,5135997⟩,
  ⟨4923782,5135229⟩,
  ⟨4922986,5134462⟩,
  ⟨4922192,5133697⟩,
  ⟨4921399,5132933⟩,
  ⟨4920607,5132170⟩,
  ⟨4919817,5131409⟩,
  ⟨4919029,5130650⟩,
  ⟨4918242,5129891⟩,
  ⟨4917456,5129134⟩,
  ⟨4916672,5128379⟩,
  ⟨4915889,5127625⟩,
  ⟨4915108,5126872⟩,
  ⟨4914328,5126121⟩,
  ⟨4913550,5125372⟩,
  ⟨4912773,5124623⟩,
  ⟨4911998,5123876⟩,
  ⟨4911223,5123130⟩,
  ⟨4910451,5122386⟩,
  ⟨4909680,5121643⟩,
  ⟨4908910,5120902⟩,
  ⟨4908141,5120161⟩,
  ⟨4907374,5119423⟩
]

theorem screenA294200Block00480_00512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00480 screenA294200Boundary00512 screenA294200Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 480 screenA294200Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00000_00064 : List CellEndpoint := screenA294200Rows00000_00032++screenA294200Rows00032_00064
theorem screenA294200Block00000_00064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary00064 screenA294200Rows00000_00064 :=
  screenA294200Block00000_00032.append screenA294200Block00032_00064

def screenA294200Rows00064_00128 : List CellEndpoint := screenA294200Rows00064_00096++screenA294200Rows00096_00128
theorem screenA294200Block00064_00128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00064 screenA294200Boundary00128 screenA294200Rows00064_00128 :=
  screenA294200Block00064_00096.append screenA294200Block00096_00128

def screenA294200Rows00000_00128 : List CellEndpoint := screenA294200Rows00000_00064++screenA294200Rows00064_00128
theorem screenA294200Block00000_00128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary00128 screenA294200Rows00000_00128 :=
  screenA294200Block00000_00064.append screenA294200Block00064_00128

def screenA294200Rows00128_00192 : List CellEndpoint := screenA294200Rows00128_00160++screenA294200Rows00160_00192
theorem screenA294200Block00128_00192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00128 screenA294200Boundary00192 screenA294200Rows00128_00192 :=
  screenA294200Block00128_00160.append screenA294200Block00160_00192

def screenA294200Rows00192_00256 : List CellEndpoint := screenA294200Rows00192_00224++screenA294200Rows00224_00256
theorem screenA294200Block00192_00256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00192 screenA294200Boundary00256 screenA294200Rows00192_00256 :=
  screenA294200Block00192_00224.append screenA294200Block00224_00256

def screenA294200Rows00128_00256 : List CellEndpoint := screenA294200Rows00128_00192++screenA294200Rows00192_00256
theorem screenA294200Block00128_00256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00128 screenA294200Boundary00256 screenA294200Rows00128_00256 :=
  screenA294200Block00128_00192.append screenA294200Block00192_00256

def screenA294200Rows00000_00256 : List CellEndpoint := screenA294200Rows00000_00128++screenA294200Rows00128_00256
theorem screenA294200Block00000_00256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary00256 screenA294200Rows00000_00256 :=
  screenA294200Block00000_00128.append screenA294200Block00128_00256

def screenA294200Rows00256_00320 : List CellEndpoint := screenA294200Rows00256_00288++screenA294200Rows00288_00320
theorem screenA294200Block00256_00320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00256 screenA294200Boundary00320 screenA294200Rows00256_00320 :=
  screenA294200Block00256_00288.append screenA294200Block00288_00320

def screenA294200Rows00320_00384 : List CellEndpoint := screenA294200Rows00320_00352++screenA294200Rows00352_00384
theorem screenA294200Block00320_00384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00320 screenA294200Boundary00384 screenA294200Rows00320_00384 :=
  screenA294200Block00320_00352.append screenA294200Block00352_00384

def screenA294200Rows00256_00384 : List CellEndpoint := screenA294200Rows00256_00320++screenA294200Rows00320_00384
theorem screenA294200Block00256_00384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00256 screenA294200Boundary00384 screenA294200Rows00256_00384 :=
  screenA294200Block00256_00320.append screenA294200Block00320_00384

def screenA294200Rows00384_00448 : List CellEndpoint := screenA294200Rows00384_00416++screenA294200Rows00416_00448
theorem screenA294200Block00384_00448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00384 screenA294200Boundary00448 screenA294200Rows00384_00448 :=
  screenA294200Block00384_00416.append screenA294200Block00416_00448

def screenA294200Rows00448_00512 : List CellEndpoint := screenA294200Rows00448_00480++screenA294200Rows00480_00512
theorem screenA294200Block00448_00512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00448 screenA294200Boundary00512 screenA294200Rows00448_00512 :=
  screenA294200Block00448_00480.append screenA294200Block00480_00512

def screenA294200Rows00384_00512 : List CellEndpoint := screenA294200Rows00384_00448++screenA294200Rows00448_00512
theorem screenA294200Block00384_00512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00384 screenA294200Boundary00512 screenA294200Rows00384_00512 :=
  screenA294200Block00384_00448.append screenA294200Block00448_00512

def screenA294200Rows00256_00512 : List CellEndpoint := screenA294200Rows00256_00384++screenA294200Rows00384_00512
theorem screenA294200Block00256_00512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00256 screenA294200Boundary00512 screenA294200Rows00256_00512 :=
  screenA294200Block00256_00384.append screenA294200Block00384_00512

def screenA294200Rows00000_00512 : List CellEndpoint := screenA294200Rows00000_00256++screenA294200Rows00256_00512
theorem screenA294200Block00000_00512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary00512 screenA294200Rows00000_00512 :=
  screenA294200Block00000_00256.append screenA294200Block00256_00512

end V8.RealModel.ScreenGrid
