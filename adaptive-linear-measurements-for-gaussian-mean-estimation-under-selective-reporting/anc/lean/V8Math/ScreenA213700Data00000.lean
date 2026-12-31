import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows00000_00032 : List CellEndpoint := [
  ⟨6908205,8000000⟩,
  ⟨6708727,7062440⟩,
  ⟨6589355,6867272⟩,
  ⟨6503386,6750592⟩,
  ⟨6435947,6666618⟩,
  ⟨6380339,6600777⟩,
  ⟨6332959,6546510⟩,
  ⟨6291641,6500289⟩,
  ⟨6254980,6459995⟩,
  ⟨6222011,6424253⟩,
  ⟨6192042,6392118⟩,
  ⟨6164562,6362915⟩,
  ⟨6139179,6336142⟩,
  ⟨6115588,6311418⟩,
  ⟨6093548,6288444⟩,
  ⟨6072862,6266984⟩,
  ⟨6053368,6246845⟩,
  ⟨6034935,6227872⟩,
  ⟨6017449,6209932⟩,
  ⟨6000815,6192917⟩,
  ⟨5984953,6176733⟩,
  ⟨5969791,6161302⟩,
  ⟨5955268,6146554⟩,
  ⟨5941333,6132431⟩,
  ⟨5927937,6118879⟩,
  ⟨5915039,6105854⟩,
  ⟨5902603,6093315⟩,
  ⟨5890596,6081226⟩,
  ⟨5878988,6069555⟩,
  ⟨5867753,6058273⟩,
  ⟨5856867,6047355⟩,
  ⟨5846308,6036777⟩
]

theorem screenA213700Block00000_00032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary00032 screenA213700Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 0 screenA213700Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00032_00064 : List CellEndpoint := [
  ⟨5836057,6026518⟩,
  ⟨5826096,6016558⟩,
  ⟨5816407,6006881⟩,
  ⟨5806978,5997471⟩,
  ⟨5797792,5988312⟩,
  ⟨5788838,5979391⟩,
  ⟨5780105,5970696⟩,
  ⟨5771580,5962215⟩,
  ⟨5763254,5953938⟩,
  ⟨5755118,5945855⟩,
  ⟨5747163,5937956⟩,
  ⟨5739381,5930234⟩,
  ⟨5731764,5922680⟩,
  ⟨5724305,5915287⟩,
  ⟨5716997,5908048⟩,
  ⟨5709835,5900956⟩,
  ⟨5702813,5894006⟩,
  ⟨5695924,5887192⟩,
  ⟨5689164,5880508⟩,
  ⟨5682528,5873949⟩,
  ⟨5676011,5867511⟩,
  ⟨5669609,5861190⟩,
  ⟨5663318,5854980⟩,
  ⟨5657134,5848878⟩,
  ⟨5651053,5842880⟩,
  ⟨5645071,5836982⟩,
  ⟨5639187,5831181⟩,
  ⟨5633395,5825475⟩,
  ⟨5627694,5819859⟩,
  ⟨5622080,5814331⟩,
  ⟨5616550,5808888⟩,
  ⟨5611103,5803527⟩
]

theorem screenA213700Block00032_00064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00032 screenA213700Boundary00064 screenA213700Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 32 screenA213700Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00064_00096 : List CellEndpoint := [
  ⟨5605735,5798246⟩,
  ⟨5600445,5793043⟩,
  ⟨5595229,5787914⟩,
  ⟨5590087,5782859⟩,
  ⟨5585015,5777874⟩,
  ⟨5580011,5772958⟩,
  ⟨5575075,5768109⟩,
  ⟨5570203,5763325⟩,
  ⟨5565395,5758604⟩,
  ⟨5560648,5753945⟩,
  ⟨5555962,5749346⟩,
  ⟨5551333,5744805⟩,
  ⟨5546762,5740321⟩,
  ⟨5542246,5735892⟩,
  ⟨5537784,5731517⟩,
  ⟨5533375,5727194⟩,
  ⟨5529018,5722924⟩,
  ⟨5524711,5718703⟩,
  ⟨5520453,5714531⟩,
  ⟨5516242,5710407⟩,
  ⟨5512079,5706329⟩,
  ⟨5507962,5702297⟩,
  ⟨5503889,5698309⟩,
  ⟨5499860,5694365⟩,
  ⟨5495874,5690464⟩,
  ⟨5491929,5686604⟩,
  ⟨5488026,5682785⟩,
  ⟨5484163,5679005⟩,
  ⟨5480339,5675265⟩,
  ⟨5476553,5671563⟩,
  ⟨5472805,5667898⟩,
  ⟨5469094,5664269⟩
]

theorem screenA213700Block00064_00096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00064 screenA213700Boundary00096 screenA213700Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 64 screenA213700Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00096_00128 : List CellEndpoint := [
  ⟨5465419,5660677⟩,
  ⟨5461779,5657119⟩,
  ⟨5458174,5653596⟩,
  ⟨5454603,5650107⟩,
  ⟨5451066,5646651⟩,
  ⟨5447561,5643227⟩,
  ⟨5444088,5639835⟩,
  ⟨5440647,5636474⟩,
  ⟨5437237,5633144⟩,
  ⟨5433857,5629844⟩,
  ⟨5430507,5626573⟩,
  ⟨5427186,5623331⟩,
  ⟨5423894,5620118⟩,
  ⟨5420630,5616932⟩,
  ⟨5417393,5613774⟩,
  ⟨5414184,5610643⟩,
  ⟨5411002,5607538⟩,
  ⟨5407846,5604460⟩,
  ⟨5404716,5601406⟩,
  ⟨5401611,5598378⟩,
  ⟨5398531,5595375⟩,
  ⟨5395476,5592396⟩,
  ⟨5392445,5589441⟩,
  ⟨5389438,5586509⟩,
  ⟨5386454,5583601⟩,
  ⟨5383493,5580715⟩,
  ⟨5380555,5577851⟩,
  ⟨5377639,5575010⟩,
  ⟨5374745,5572190⟩,
  ⟨5371873,5569391⟩,
  ⟨5369022,5566614⟩,
  ⟨5366192,5563857⟩
]

theorem screenA213700Block00096_00128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00096 screenA213700Boundary00128 screenA213700Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 96 screenA213700Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00128_00160 : List CellEndpoint := [
  ⟨5363383,5561120⟩,
  ⟨5360593,5558404⟩,
  ⟨5357824,5555707⟩,
  ⟨5355075,5553030⟩,
  ⟨5352345,5550371⟩,
  ⟨5349634,5547732⟩,
  ⟨5346943,5545111⟩,
  ⟨5344269,5542509⟩,
  ⟨5341614,5539925⟩,
  ⟨5338978,5537358⟩,
  ⟨5336359,5534809⟩,
  ⟨5333757,5532278⟩,
  ⟨5331173,5529763⟩,
  ⟨5328606,5527265⟩,
  ⟨5326056,5524784⟩,
  ⟨5323522,5522320⟩,
  ⟨5321005,5519871⟩,
  ⟨5318504,5517438⟩,
  ⟨5316019,5515021⟩,
  ⟨5313550,5512620⟩,
  ⟨5311097,5510234⟩,
  ⟨5308659,5507863⟩,
  ⟨5306235,5505506⟩,
  ⟨5303827,5503165⟩,
  ⟨5301434,5500838⟩,
  ⟨5299055,5498526⟩,
  ⟨5296691,5496227⟩,
  ⟨5294341,5493943⟩,
  ⟨5292005,5491672⟩,
  ⟨5289682,5489415⟩,
  ⟨5287374,5487172⟩,
  ⟨5285079,5484941⟩
]

theorem screenA213700Block00128_00160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00128 screenA213700Boundary00160 screenA213700Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 128 screenA213700Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00160_00192 : List CellEndpoint := [
  ⟨5282797,5482724⟩,
  ⟨5280529,5480520⟩,
  ⟨5278274,5478329⟩,
  ⟨5276031,5476150⟩,
  ⟨5273802,5473984⟩,
  ⟨5271585,5471830⟩,
  ⟨5269380,5469689⟩,
  ⟨5267188,5467559⟩,
  ⟨5265007,5465442⟩,
  ⟨5262839,5463336⟩,
  ⟨5260683,5461242⟩,
  ⟨5258538,5459159⟩,
  ⟨5256406,5457088⟩,
  ⟨5254284,5455029⟩,
  ⟨5252174,5452980⟩,
  ⟨5250075,5450942⟩,
  ⟨5247988,5448915⟩,
  ⟨5245911,5446899⟩,
  ⟨5243845,5444894⟩,
  ⟨5241790,5442899⟩,
  ⟨5239745,5440915⟩,
  ⟨5237711,5438941⟩,
  ⟨5235688,5436977⟩,
  ⟨5233675,5435023⟩,
  ⟨5231672,5433080⟩,
  ⟨5229679,5431146⟩,
  ⟨5227696,5429222⟩,
  ⟨5225723,5427307⟩,
  ⟨5223759,5425402⟩,
  ⟨5221806,5423507⟩,
  ⟨5219862,5421621⟩,
  ⟨5217927,5419744⟩
]

theorem screenA213700Block00160_00192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00160 screenA213700Boundary00192 screenA213700Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 160 screenA213700Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00192_00224 : List CellEndpoint := [
  ⟨5216002,5417877⟩,
  ⟨5214086,5416019⟩,
  ⟨5212179,5414169⟩,
  ⟨5210282,5412329⟩,
  ⟨5208393,5410497⟩,
  ⟨5206513,5408674⟩,
  ⟨5204642,5406860⟩,
  ⟨5202780,5405054⟩,
  ⟨5200927,5403257⟩,
  ⟨5199082,5401468⟩,
  ⟨5197246,5399688⟩,
  ⟨5195418,5397916⟩,
  ⟨5193598,5396152⟩,
  ⟨5191787,5394396⟩,
  ⟨5189984,5392648⟩,
  ⟨5188189,5390908⟩,
  ⟨5186402,5389176⟩,
  ⟨5184623,5387451⟩,
  ⟨5182852,5385735⟩,
  ⟨5181088,5384026⟩,
  ⟨5179333,5382324⟩,
  ⟨5177585,5380630⟩,
  ⟨5175844,5378944⟩,
  ⟨5174112,5377265⟩,
  ⟨5172386,5375593⟩,
  ⟨5170668,5373929⟩,
  ⟨5168958,5372271⟩,
  ⟨5167254,5370621⟩,
  ⟨5165558,5368978⟩,
  ⟨5163869,5367341⟩,
  ⟨5162187,5365712⟩,
  ⟨5160512,5364090⟩
]

theorem screenA213700Block00192_00224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00192 screenA213700Boundary00224 screenA213700Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 192 screenA213700Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00224_00256 : List CellEndpoint := [
  ⟨5158844,5362474⟩,
  ⟨5157183,5360865⟩,
  ⟨5155529,5359263⟩,
  ⟨5153882,5357667⟩,
  ⟨5152241,5356078⟩,
  ⟨5150607,5354495⟩,
  ⟨5148979,5352919⟩,
  ⟨5147359,5351350⟩,
  ⟨5145744,5349786⟩,
  ⟨5144136,5348229⟩,
  ⟨5142535,5346679⟩,
  ⟨5140939,5345134⟩,
  ⟨5139350,5343595⟩,
  ⟨5137768,5342063⟩,
  ⟨5136191,5340537⟩,
  ⟨5134621,5339016⟩,
  ⟨5133056,5337502⟩,
  ⟨5131498,5335994⟩,
  ⟨5129946,5334491⟩,
  ⟨5128399,5332994⟩,
  ⟨5126859,5331503⟩,
  ⟨5125324,5330018⟩,
  ⟨5123796,5328538⟩,
  ⟨5122272,5327064⟩,
  ⟨5120755,5325595⟩,
  ⟨5119243,5324132⟩,
  ⟨5117737,5322675⟩,
  ⟨5116237,5321223⟩,
  ⟨5114742,5319776⟩,
  ⟨5113252,5318335⟩,
  ⟨5111768,5316899⟩,
  ⟨5110290,5315468⟩
]

theorem screenA213700Block00224_00256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00224 screenA213700Boundary00256 screenA213700Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 224 screenA213700Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00256_00288 : List CellEndpoint := [
  ⟨5108816,5314043⟩,
  ⟨5107349,5312623⟩,
  ⟨5105886,5311207⟩,
  ⟨5104428,5309798⟩,
  ⟨5102976,5308393⟩,
  ⟨5101529,5306993⟩,
  ⟨5100087,5305598⟩,
  ⟨5098651,5304208⟩,
  ⟨5097219,5302823⟩,
  ⟨5095792,5301443⟩,
  ⟨5094370,5300068⟩,
  ⟨5092954,5298698⟩,
  ⟨5091542,5297332⟩,
  ⟨5090135,5295971⟩,
  ⟨5088733,5294615⟩,
  ⟨5087335,5293264⟩,
  ⟨5085943,5291917⟩,
  ⟨5084555,5290575⟩,
  ⟨5083172,5289238⟩,
  ⟨5081793,5287905⟩,
  ⟨5080419,5286576⟩,
  ⟨5079050,5285252⟩,
  ⟨5077685,5283933⟩,
  ⟨5076325,5282618⟩,
  ⟨5074970,5281307⟩,
  ⟨5073618,5280001⟩,
  ⟨5072272,5278699⟩,
  ⟨5070929,5277401⟩,
  ⟨5069592,5276108⟩,
  ⟨5068258,5274819⟩,
  ⟨5066929,5273534⟩,
  ⟨5065604,5272253⟩
]

theorem screenA213700Block00256_00288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00256 screenA213700Boundary00288 screenA213700Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 256 screenA213700Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00288_00320 : List CellEndpoint := [
  ⟨5064283,5270977⟩,
  ⟨5062967,5269704⟩,
  ⟨5061655,5268436⟩,
  ⟨5060347,5267172⟩,
  ⟨5059043,5265912⟩,
  ⟨5057743,5264656⟩,
  ⟨5056448,5263404⟩,
  ⟨5055156,5262156⟩,
  ⟨5053869,5260911⟩,
  ⟨5052585,5259671⟩,
  ⟨5051306,5258435⟩,
  ⟨5050030,5257202⟩,
  ⟨5048759,5255974⟩,
  ⟨5047491,5254749⟩,
  ⟨5046228,5253528⟩,
  ⟨5044968,5252310⟩,
  ⟨5043712,5251097⟩,
  ⟨5042459,5249887⟩,
  ⟨5041211,5248681⟩,
  ⟨5039966,5247479⟩,
  ⟨5038726,5246280⟩,
  ⟨5037488,5245085⟩,
  ⟨5036255,5243893⟩,
  ⟨5035025,5242705⟩,
  ⟨5033799,5241521⟩,
  ⟨5032577,5240340⟩,
  ⟨5031358,5239163⟩,
  ⟨5030143,5237989⟩,
  ⟨5028931,5236818⟩,
  ⟨5027723,5235652⟩,
  ⟨5026518,5234488⟩,
  ⟨5025317,5233328⟩
]

theorem screenA213700Block00288_00320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00288 screenA213700Boundary00320 screenA213700Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 288 screenA213700Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00320_00352 : List CellEndpoint := [
  ⟨5024119,5232171⟩,
  ⟨5022925,5231018⟩,
  ⟨5021734,5229868⟩,
  ⟨5020547,5228721⟩,
  ⟨5019363,5227578⟩,
  ⟨5018183,5226438⟩,
  ⟨5017005,5225301⟩,
  ⟨5015832,5224168⟩,
  ⟨5014661,5223038⟩,
  ⟨5013494,5221911⟩,
  ⟨5012330,5220787⟩,
  ⟨5011169,5219666⟩,
  ⟨5010012,5218549⟩,
  ⟨5008857,5217434⟩,
  ⟨5007706,5216323⟩,
  ⟨5006558,5215215⟩,
  ⟨5005414,5214110⟩,
  ⟨5004272,5213008⟩,
  ⟨5003134,5211909⟩,
  ⟨5001999,5210813⟩,
  ⟨5000866,5209720⟩,
  ⟨4999737,5208630⟩,
  ⟨4998611,5207543⟩,
  ⟨4997488,5206459⟩,
  ⟨4996368,5205378⟩,
  ⟨4995251,5204300⟩,
  ⟨4994137,5203225⟩,
  ⟨4993026,5202152⟩,
  ⟨4991918,5201083⟩,
  ⟨4990813,5200016⟩,
  ⟨4989711,5198952⟩,
  ⟨4988612,5197892⟩
]

theorem screenA213700Block00320_00352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00320 screenA213700Boundary00352 screenA213700Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 320 screenA213700Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00352_00384 : List CellEndpoint := [
  ⟨4987515,5196834⟩,
  ⟨4986422,5195778⟩,
  ⟨4985331,5194726⟩,
  ⟨4984243,5193676⟩,
  ⟨4983158,5192629⟩,
  ⟨4982076,5191585⟩,
  ⟨4980997,5190543⟩,
  ⟨4979920,5189505⟩,
  ⟨4978846,5188468⟩,
  ⟨4977775,5187435⟩,
  ⟨4976707,5186404⟩,
  ⟨4975641,5185376⟩,
  ⟨4974579,5184351⟩,
  ⟨4973518,5183328⟩,
  ⟨4972461,5182308⟩,
  ⟨4971406,5181290⟩,
  ⟨4970354,5180275⟩,
  ⟨4969304,5179263⟩,
  ⟨4968257,5178253⟩,
  ⟨4967213,5177245⟩,
  ⟨4966172,5176240⟩,
  ⟨4965132,5175238⟩,
  ⟨4964096,5174238⟩,
  ⟨4963062,5173241⟩,
  ⟨4962031,5172246⟩,
  ⟨4961002,5171254⟩,
  ⟨4959975,5170264⟩,
  ⟨4958951,5169276⟩,
  ⟨4957930,5168291⟩,
  ⟨4956911,5167309⟩,
  ⟨4955895,5166328⟩,
  ⟨4954881,5165350⟩
]

theorem screenA213700Block00352_00384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00352 screenA213700Boundary00384 screenA213700Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 352 screenA213700Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00384_00416 : List CellEndpoint := [
  ⟨4953869,5164375⟩,
  ⟨4952860,5163402⟩,
  ⟨4951854,5162431⟩,
  ⟨4950849,5161463⟩,
  ⟨4949847,5160496⟩,
  ⟨4948848,5159533⟩,
  ⟨4947851,5158571⟩,
  ⟨4946856,5157612⟩,
  ⟨4945864,5156655⟩,
  ⟨4944874,5155700⟩,
  ⟨4943886,5154748⟩,
  ⟨4942901,5153798⟩,
  ⟨4941918,5152850⟩,
  ⟨4940937,5151904⟩,
  ⟨4939958,5150961⟩,
  ⟨4938982,5150020⟩,
  ⟨4938008,5149081⟩,
  ⟨4937036,5148144⟩,
  ⟨4936067,5147209⟩,
  ⟨4935099,5146277⟩,
  ⟨4934134,5145346⟩,
  ⟨4933171,5144418⟩,
  ⟨4932211,5143492⟩,
  ⟨4931252,5142568⟩,
  ⟨4930296,5141646⟩,
  ⟨4929342,5140726⟩,
  ⟨4928390,5139809⟩,
  ⟨4927440,5138893⟩,
  ⟨4926492,5137980⟩,
  ⟨4925546,5137068⟩,
  ⟨4924603,5136159⟩,
  ⟨4923662,5135252⟩
]

theorem screenA213700Block00384_00416 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00384 screenA213700Boundary00416 screenA213700Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 384 screenA213700Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00416_00448 : List CellEndpoint := [
  ⟨4922722,5134346⟩,
  ⟨4921785,5133443⟩,
  ⟨4920850,5132542⟩,
  ⟨4919917,5131643⟩,
  ⟨4918986,5130745⟩,
  ⟨4918057,5129850⟩,
  ⟨4917130,5128957⟩,
  ⟨4916205,5128065⟩,
  ⟨4915282,5127176⟩,
  ⟨4914361,5126289⟩,
  ⟨4913442,5125403⟩,
  ⟨4912525,5124520⟩,
  ⟨4911611,5123638⟩,
  ⟨4910698,5122758⟩,
  ⟨4909787,5121880⟩,
  ⟨4908878,5121005⟩,
  ⟨4907970,5120131⟩,
  ⟨4907065,5119258⟩,
  ⟨4906162,5118388⟩,
  ⟨4905261,5117520⟩,
  ⟨4904361,5116653⟩,
  ⟨4903464,5115789⟩,
  ⟨4902568,5114926⟩,
  ⟨4901675,5114065⟩,
  ⟨4900783,5113206⟩,
  ⟨4899893,5112348⟩,
  ⟨4899005,5111493⟩,
  ⟨4898119,5110639⟩,
  ⟨4897234,5109787⟩,
  ⟨4896352,5108937⟩,
  ⟨4895471,5108088⟩,
  ⟨4894592,5107242⟩
]

theorem screenA213700Block00416_00448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00416 screenA213700Boundary00448 screenA213700Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 416 screenA213700Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00448_00480 : List CellEndpoint := [
  ⟨4893715,5106397⟩,
  ⟨4892840,5105554⟩,
  ⟨4891966,5104712⟩,
  ⟨4891094,5103873⟩,
  ⟨4890224,5103035⟩,
  ⟨4889356,5102199⟩,
  ⟨4888490,5101364⟩,
  ⟨4887625,5100532⟩,
  ⟨4886762,5099700⟩,
  ⟨4885901,5098871⟩,
  ⟨4885042,5098043⟩,
  ⟨4884184,5097217⟩,
  ⟨4883328,5096393⟩,
  ⟨4882474,5095570⟩,
  ⟨4881622,5094749⟩,
  ⟨4880771,5093930⟩,
  ⟨4879922,5093112⟩,
  ⟨4879074,5092296⟩,
  ⟨4878229,5091482⟩,
  ⟨4877385,5090669⟩,
  ⟨4876542,5089858⟩,
  ⟨4875701,5089048⟩,
  ⟨4874862,5088240⟩,
  ⟨4874025,5087434⟩,
  ⟨4873189,5086629⟩,
  ⟨4872355,5085826⟩,
  ⟨4871522,5085024⟩,
  ⟨4870691,5084224⟩,
  ⟨4869862,5083426⟩,
  ⟨4869034,5082629⟩,
  ⟨4868208,5081834⟩,
  ⟨4867384,5081040⟩
]

theorem screenA213700Block00448_00480 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00448 screenA213700Boundary00480 screenA213700Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 448 screenA213700Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00480_00512 : List CellEndpoint := [
  ⟨4866561,5080248⟩,
  ⟨4865739,5079457⟩,
  ⟨4864920,5078668⟩,
  ⟨4864101,5077880⟩,
  ⟨4863285,5077094⟩,
  ⟨4862470,5076309⟩,
  ⟨4861656,5075526⟩,
  ⟨4860844,5074744⟩,
  ⟨4860034,5073964⟩,
  ⟨4859225,5073185⟩,
  ⟨4858417,5072408⟩,
  ⟨4857611,5071632⟩,
  ⟨4856807,5070858⟩,
  ⟨4856004,5070085⟩,
  ⟨4855203,5069314⟩,
  ⟨4854403,5068544⟩,
  ⟨4853605,5067775⟩,
  ⟨4852808,5067008⟩,
  ⟨4852012,5066243⟩,
  ⟨4851218,5065479⟩,
  ⟨4850426,5064716⟩,
  ⟨4849635,5063955⟩,
  ⟨4848845,5063195⟩,
  ⟨4848057,5062436⟩,
  ⟨4847270,5061679⟩,
  ⟨4846485,5060923⟩,
  ⟨4845701,5060169⟩,
  ⟨4844919,5059416⟩,
  ⟨4844138,5058665⟩,
  ⟨4843358,5057914⟩,
  ⟨4842580,5057166⟩,
  ⟨4841803,5056418⟩
]

theorem screenA213700Block00480_00512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00480 screenA213700Boundary00512 screenA213700Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 480 screenA213700Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00000_00064 : List CellEndpoint := screenA213700Rows00000_00032++screenA213700Rows00032_00064
theorem screenA213700Block00000_00064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary00064 screenA213700Rows00000_00064 :=
  screenA213700Block00000_00032.append screenA213700Block00032_00064

def screenA213700Rows00064_00128 : List CellEndpoint := screenA213700Rows00064_00096++screenA213700Rows00096_00128
theorem screenA213700Block00064_00128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00064 screenA213700Boundary00128 screenA213700Rows00064_00128 :=
  screenA213700Block00064_00096.append screenA213700Block00096_00128

def screenA213700Rows00000_00128 : List CellEndpoint := screenA213700Rows00000_00064++screenA213700Rows00064_00128
theorem screenA213700Block00000_00128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary00128 screenA213700Rows00000_00128 :=
  screenA213700Block00000_00064.append screenA213700Block00064_00128

def screenA213700Rows00128_00192 : List CellEndpoint := screenA213700Rows00128_00160++screenA213700Rows00160_00192
theorem screenA213700Block00128_00192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00128 screenA213700Boundary00192 screenA213700Rows00128_00192 :=
  screenA213700Block00128_00160.append screenA213700Block00160_00192

def screenA213700Rows00192_00256 : List CellEndpoint := screenA213700Rows00192_00224++screenA213700Rows00224_00256
theorem screenA213700Block00192_00256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00192 screenA213700Boundary00256 screenA213700Rows00192_00256 :=
  screenA213700Block00192_00224.append screenA213700Block00224_00256

def screenA213700Rows00128_00256 : List CellEndpoint := screenA213700Rows00128_00192++screenA213700Rows00192_00256
theorem screenA213700Block00128_00256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00128 screenA213700Boundary00256 screenA213700Rows00128_00256 :=
  screenA213700Block00128_00192.append screenA213700Block00192_00256

def screenA213700Rows00000_00256 : List CellEndpoint := screenA213700Rows00000_00128++screenA213700Rows00128_00256
theorem screenA213700Block00000_00256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary00256 screenA213700Rows00000_00256 :=
  screenA213700Block00000_00128.append screenA213700Block00128_00256

def screenA213700Rows00256_00320 : List CellEndpoint := screenA213700Rows00256_00288++screenA213700Rows00288_00320
theorem screenA213700Block00256_00320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00256 screenA213700Boundary00320 screenA213700Rows00256_00320 :=
  screenA213700Block00256_00288.append screenA213700Block00288_00320

def screenA213700Rows00320_00384 : List CellEndpoint := screenA213700Rows00320_00352++screenA213700Rows00352_00384
theorem screenA213700Block00320_00384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00320 screenA213700Boundary00384 screenA213700Rows00320_00384 :=
  screenA213700Block00320_00352.append screenA213700Block00352_00384

def screenA213700Rows00256_00384 : List CellEndpoint := screenA213700Rows00256_00320++screenA213700Rows00320_00384
theorem screenA213700Block00256_00384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00256 screenA213700Boundary00384 screenA213700Rows00256_00384 :=
  screenA213700Block00256_00320.append screenA213700Block00320_00384

def screenA213700Rows00384_00448 : List CellEndpoint := screenA213700Rows00384_00416++screenA213700Rows00416_00448
theorem screenA213700Block00384_00448 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00384 screenA213700Boundary00448 screenA213700Rows00384_00448 :=
  screenA213700Block00384_00416.append screenA213700Block00416_00448

def screenA213700Rows00448_00512 : List CellEndpoint := screenA213700Rows00448_00480++screenA213700Rows00480_00512
theorem screenA213700Block00448_00512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00448 screenA213700Boundary00512 screenA213700Rows00448_00512 :=
  screenA213700Block00448_00480.append screenA213700Block00480_00512

def screenA213700Rows00384_00512 : List CellEndpoint := screenA213700Rows00384_00448++screenA213700Rows00448_00512
theorem screenA213700Block00384_00512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00384 screenA213700Boundary00512 screenA213700Rows00384_00512 :=
  screenA213700Block00384_00448.append screenA213700Block00448_00512

def screenA213700Rows00256_00512 : List CellEndpoint := screenA213700Rows00256_00384++screenA213700Rows00384_00512
theorem screenA213700Block00256_00512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00256 screenA213700Boundary00512 screenA213700Rows00256_00512 :=
  screenA213700Block00256_00384.append screenA213700Block00384_00512

def screenA213700Rows00000_00512 : List CellEndpoint := screenA213700Rows00000_00256++screenA213700Rows00256_00512
theorem screenA213700Block00000_00512 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary00512 screenA213700Rows00000_00512 :=
  screenA213700Block00000_00256.append screenA213700Block00256_00512

end V8.RealModel.ScreenGrid
