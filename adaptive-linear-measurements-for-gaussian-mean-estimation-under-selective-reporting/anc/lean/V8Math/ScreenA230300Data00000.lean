import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows00000_00032 : List CellEndpoint := [
  ⟨6918958,8000000⟩,
  ⟨6719787,7072968⟩,
  ⟨6600606,6878086⟩,
  ⟨6514780,6761586⟩,
  ⟨6447455,6677744⟩,
  ⟨6391942,6612010⟩,
  ⟨6344645,6557832⟩,
  ⟨6303400,6511688⟩,
  ⟨6266805,6471462⟩,
  ⟨6233895,6435780⟩,
  ⟨6203982,6403701⟩,
  ⟨6176552,6374549⟩,
  ⟨6151216,6347823⟩,
  ⟨6127670,6323142⟩,
  ⟨6105671,6300209⟩,
  ⟨6085024,6278787⟩,
  ⟨6065568,6258685⟩,
  ⟨6047170,6239746⟩,
  ⟨6029718,6221839⟩,
  ⟨6013116,6204855⟩,
  ⟨5997284,6188701⟩,
  ⟨5982152,6173298⟩,
  ⟨5967658,6158578⟩,
  ⟨5953750,6144481⟩,
  ⟨5940381,6130955⟩,
  ⟨5927509,6117954⟩,
  ⟨5915098,6105438⟩,
  ⟨5903115,6093372⟩,
  ⟨5891530,6081723⟩,
  ⟨5880318,6070463⟩,
  ⟨5869454,6059566⟩,
  ⟨5858917,6049008⟩
]

theorem screenA230300Block00000_00032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary00032 screenA230300Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 0 screenA230300Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00032_00064 : List CellEndpoint := [
  ⟨5848687,6038769⟩,
  ⟨5838746,6028829⟩,
  ⟨5829078,6019170⟩,
  ⟨5819667,6009778⟩,
  ⟨5810501,6000637⟩,
  ⟨5801566,5991734⟩,
  ⟨5792850,5983056⟩,
  ⟨5784343,5974592⟩,
  ⟨5776035,5966331⟩,
  ⟨5767916,5958263⟩,
  ⟨5759978,5950381⟩,
  ⟨5752212,5942674⟩,
  ⟨5744611,5935135⟩,
  ⟨5737168,5927756⟩,
  ⟨5729876,5920532⟩,
  ⟨5722729,5913454⟩,
  ⟨5715721,5906518⟩,
  ⟨5708847,5899718⟩,
  ⟨5702102,5893047⟩,
  ⟨5695480,5886502⟩,
  ⟨5688977,5880077⟩,
  ⟨5682589,5873768⟩,
  ⟨5676311,5867571⟩,
  ⟨5670140,5861481⟩,
  ⟨5664073,5855495⟩,
  ⟨5658104,5849610⟩,
  ⟨5652232,5843821⟩,
  ⟨5646454,5838126⟩,
  ⟨5640765,5832522⟩,
  ⟨5635163,5827005⟩,
  ⟨5629646,5821573⟩,
  ⟨5624211,5816224⟩
]

theorem screenA230300Block00032_00064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00032 screenA230300Boundary00064 screenA230300Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 32 screenA230300Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00064_00096 : List CellEndpoint := [
  ⟨5618855,5810954⟩,
  ⟨5613576,5805761⟩,
  ⟨5608372,5800643⟩,
  ⟨5603241,5795598⟩,
  ⟨5598180,5790624⟩,
  ⟨5593188,5785719⟩,
  ⟨5588262,5780880⟩,
  ⟨5583401,5776106⟩,
  ⟨5578604,5771395⟩,
  ⟨5573868,5766745⟩,
  ⟨5569192,5762156⟩,
  ⟨5564574,5757624⟩,
  ⟨5560013,5753149⟩,
  ⟨5555507,5748730⟩,
  ⟨5551055,5744364⟩,
  ⟨5546656,5740051⟩,
  ⟨5542309,5735789⟩,
  ⟨5538011,5731577⟩,
  ⟨5533763,5727414⟩,
  ⟨5529562,5723299⟩,
  ⟨5525408,5719230⟩,
  ⟨5521300,5715207⟩,
  ⟨5517237,5711228⟩,
  ⟨5513217,5707292⟩,
  ⟨5509240,5703399⟩,
  ⟨5505305,5699547⟩,
  ⟨5501410,5695736⟩,
  ⟨5497556,5691965⟩,
  ⟨5493740,5688233⟩,
  ⟨5489964,5684538⟩,
  ⟨5486224,5680881⟩,
  ⟨5482522,5677261⟩
]

theorem screenA230300Block00064_00096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00064 screenA230300Boundary00096 screenA230300Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 64 screenA230300Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00096_00128 : List CellEndpoint := [
  ⟨5478855,5673676⟩,
  ⟨5475224,5670126⟩,
  ⟨5471627,5666611⟩,
  ⟨5468065,5663129⟩,
  ⟨5464535,5659680⟩,
  ⟨5461039,5656264⟩,
  ⟨5457574,5652879⟩,
  ⟨5454141,5649526⟩,
  ⟨5450738,5646203⟩,
  ⟨5447366,5642910⟩,
  ⟨5444024,5639646⟩,
  ⟨5440711,5636412⟩,
  ⟨5437426,5633205⟩,
  ⟨5434170,5630027⟩,
  ⟨5430941,5626876⟩,
  ⟨5427740,5623752⟩,
  ⟨5424565,5620654⟩,
  ⟨5421416,5617582⟩,
  ⟨5418294,5614535⟩,
  ⟨5415196,5611514⟩,
  ⟨5412124,5608517⟩,
  ⟨5409076,5605545⟩,
  ⟨5406052,5602596⟩,
  ⟨5403052,5599671⟩,
  ⟨5400075,5596769⟩,
  ⟨5397121,5593889⟩,
  ⟨5394190,5591032⟩,
  ⟨5391281,5588197⟩,
  ⟨5388394,5585384⟩,
  ⟨5385529,5582591⟩,
  ⟨5382685,5579820⟩,
  ⟨5379861,5577069⟩
]

theorem screenA230300Block00096_00128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00096 screenA230300Boundary00128 screenA230300Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 96 screenA230300Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00128_00160 : List CellEndpoint := [
  ⟨5377059,5574339⟩,
  ⟨5374276,5571628⟩,
  ⟨5371514,5568938⟩,
  ⟨5368771,5566266⟩,
  ⟨5366048,5563614⟩,
  ⟨5363343,5560981⟩,
  ⟨5360658,5558366⟩,
  ⟨5357991,5555769⟩,
  ⟨5355343,5553191⟩,
  ⟨5352712,5550630⟩,
  ⟨5350100,5548087⟩,
  ⟨5347504,5545561⟩,
  ⟨5344927,5543052⟩,
  ⟨5342366,5540560⟩,
  ⟨5339822,5538085⟩,
  ⟨5337294,5535625⟩,
  ⟨5334783,5533182⟩,
  ⟨5332289,5530755⟩,
  ⟨5329810,5528344⟩,
  ⟨5327347,5525948⟩,
  ⟨5324899,5523567⟩,
  ⟨5322467,5521201⟩,
  ⟨5320050,5518851⟩,
  ⟨5317647,5516514⟩,
  ⟨5315260,5514193⟩,
  ⟨5312887,5511886⟩,
  ⟨5310528,5509592⟩,
  ⟨5308184,5507313⟩,
  ⟨5305854,5505048⟩,
  ⟨5303537,5502796⟩,
  ⟨5301234,5500558⟩,
  ⟨5298945,5498332⟩
]

theorem screenA230300Block00128_00160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00128 screenA230300Boundary00160 screenA230300Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 128 screenA230300Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00160_00192 : List CellEndpoint := [
  ⟨5296669,5496120⟩,
  ⟨5294406,5493921⟩,
  ⟨5292156,5491735⟩,
  ⟨5289919,5489562⟩,
  ⟨5287695,5487400⟩,
  ⟨5285484,5485252⟩,
  ⟨5283284,5483115⟩,
  ⟨5281097,5480990⟩,
  ⟨5278923,5478878⟩,
  ⟨5276760,5476777⟩,
  ⟨5274609,5474688⟩,
  ⟨5272470,5472610⟩,
  ⟨5270342,5470544⟩,
  ⟨5268226,5468489⟩,
  ⟨5266121,5466445⟩,
  ⟨5264028,5464412⟩,
  ⟨5261945,5462390⟩,
  ⟨5259874,5460378⟩,
  ⟨5257813,5458378⟩,
  ⟨5255763,5456388⟩,
  ⟨5253724,5454408⟩,
  ⟨5251695,5452438⟩,
  ⟨5249676,5450479⟩,
  ⟨5247668,5448530⟩,
  ⟨5245670,5446591⟩,
  ⟨5243682,5444661⟩,
  ⟨5241704,5442742⟩,
  ⟨5239736,5440832⟩,
  ⟨5237777,5438932⟩,
  ⟨5235829,5437041⟩,
  ⟨5233890,5435159⟩,
  ⟨5231960,5433287⟩
]

theorem screenA230300Block00160_00192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00160 screenA230300Boundary00192 screenA230300Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 160 screenA230300Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00192_00224 : List CellEndpoint := [
  ⟨5230039,5431424⟩,
  ⟨5228128,5429570⟩,
  ⟨5226226,5427725⟩,
  ⟨5224334,5425889⟩,
  ⟨5222450,5424061⟩,
  ⟨5220575,5422243⟩,
  ⟨5218709,5420433⟩,
  ⟨5216851,5418631⟩,
  ⟨5215003,5416838⟩,
  ⟨5213162,5415054⟩,
  ⟨5211331,5413278⟩,
  ⟨5209507,5411510⟩,
  ⟨5207692,5409750⟩,
  ⟨5205886,5407998⟩,
  ⟨5204087,5406254⟩,
  ⟨5202297,5404518⟩,
  ⟨5200514,5402790⟩,
  ⟨5198740,5401070⟩,
  ⟨5196973,5399358⟩,
  ⟨5195214,5397653⟩,
  ⟨5193463,5395955⟩,
  ⟨5191720,5394265⟩,
  ⟨5189984,5392583⟩,
  ⟨5188255,5390908⟩,
  ⟨5186534,5389240⟩,
  ⟨5184821,5387579⟩,
  ⟨5183115,5385926⟩,
  ⟨5181416,5384280⟩,
  ⟨5179724,5382640⟩,
  ⟨5178039,5381008⟩,
  ⟨5176362,5379382⟩,
  ⟨5174691,5377764⟩
]

theorem screenA230300Block00192_00224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00192 screenA230300Boundary00224 screenA230300Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 192 screenA230300Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00224_00256 : List CellEndpoint := [
  ⟨5173027,5376152⟩,
  ⟨5171370,5374547⟩,
  ⟨5169720,5372949⟩,
  ⟨5168077,5371357⟩,
  ⟨5166441,5369772⟩,
  ⟨5164811,5368193⟩,
  ⟨5163188,5366620⟩,
  ⟨5161571,5365055⟩,
  ⟨5159961,5363495⟩,
  ⟨5158357,5361942⟩,
  ⟨5156759,5360395⟩,
  ⟨5155168,5358854⟩,
  ⟨5153583,5357319⟩,
  ⟨5152005,5355790⟩,
  ⟨5150432,5354268⟩,
  ⟨5148866,5352751⟩,
  ⟨5147306,5351240⟩,
  ⟨5145752,5349735⟩,
  ⟨5144203,5348236⟩,
  ⟨5142661,5346743⟩,
  ⟨5141124,5345256⟩,
  ⟨5139594,5343774⟩,
  ⟨5138069,5342298⟩,
  ⟨5136550,5340827⟩,
  ⟨5135036,5339362⟩,
  ⟨5133529,5337903⟩,
  ⟨5132026,5336449⟩,
  ⟨5130530,5335000⟩,
  ⟨5129039,5333557⟩,
  ⟨5127553,5332120⟩,
  ⟨5126073,5330687⟩,
  ⟨5124598,5329260⟩
]

theorem screenA230300Block00224_00256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00224 screenA230300Boundary00256 screenA230300Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 224 screenA230300Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00256_00288 : List CellEndpoint := [
  ⟨5123129,5327838⟩,
  ⟨5121665,5326421⟩,
  ⟨5120206,5325009⟩,
  ⟨5118752,5323603⟩,
  ⟨5117304,5322201⟩,
  ⟨5115861,5320805⟩,
  ⟨5114423,5319414⟩,
  ⟨5112990,5318027⟩,
  ⟨5111562,5316646⟩,
  ⟨5110139,5315269⟩,
  ⟨5108721,5313897⟩,
  ⟨5107308,5312530⟩,
  ⟨5105899,5311168⟩,
  ⟨5104496,5309811⟩,
  ⟨5103098,5308458⟩,
  ⟨5101704,5307110⟩,
  ⟨5100315,5305766⟩,
  ⟨5098931,5304428⟩,
  ⟨5097551,5303093⟩,
  ⟨5096176,5301764⟩,
  ⟨5094806,5300438⟩,
  ⟨5093441,5299118⟩,
  ⟨5092080,5297802⟩,
  ⟨5090723,5296490⟩,
  ⟨5089371,5295182⟩,
  ⟨5088023,5293879⟩,
  ⟨5086680,5292581⟩,
  ⟨5085342,5291286⟩,
  ⟨5084007,5289996⟩,
  ⟨5082677,5288710⟩,
  ⟨5081352,5287428⟩,
  ⟨5080030,5286151⟩
]

theorem screenA230300Block00256_00288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00256 screenA230300Boundary00288 screenA230300Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 256 screenA230300Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00288_00320 : List CellEndpoint := [
  ⟨5078713,5284877⟩,
  ⟨5077400,5283608⟩,
  ⟨5076092,5282343⟩,
  ⟨5074787,5281082⟩,
  ⟨5073487,5279825⟩,
  ⟨5072190,5278572⟩,
  ⟨5070898,5277323⟩,
  ⟨5069610,5276078⟩,
  ⟨5068326,5274837⟩,
  ⟨5067046,5273600⟩,
  ⟨5065770,5272366⟩,
  ⟨5064498,5271137⟩,
  ⟨5063230,5269911⟩,
  ⟨5061966,5268689⟩,
  ⟨5060705,5267471⟩,
  ⟨5059449,5266257⟩,
  ⟨5058196,5265047⟩,
  ⟨5056947,5263840⟩,
  ⟨5055702,5262637⟩,
  ⟨5054461,5261437⟩,
  ⟨5053223,5260242⟩,
  ⟨5051990,5259049⟩,
  ⟨5050760,5257861⟩,
  ⟨5049533,5256676⟩,
  ⟨5048310,5255494⟩,
  ⟨5047091,5254317⟩,
  ⟨5045875,5253142⟩,
  ⟨5044663,5251971⟩,
  ⟨5043455,5250804⟩,
  ⟨5042250,5249640⟩,
  ⟨5041049,5248479⟩,
  ⟨5039851,5247322⟩
]

theorem screenA230300Block00288_00320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00288 screenA230300Boundary00320 screenA230300Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 288 screenA230300Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00320_00352 : List CellEndpoint := [
  ⟨5038656,5246168⟩,
  ⟨5037465,5245018⟩,
  ⟨5036278,5243871⟩,
  ⟨5035094,5242727⟩,
  ⟨5033913,5241587⟩,
  ⟨5032736,5240450⟩,
  ⟨5031562,5239316⟩,
  ⟨5030391,5238185⟩,
  ⟨5029224,5237058⟩,
  ⟨5028059,5235933⟩,
  ⟨5026899,5234812⟩,
  ⟨5025741,5233694⟩,
  ⟨5024587,5232580⟩,
  ⟨5023436,5231468⟩,
  ⟨5022288,5230360⟩,
  ⟨5021143,5229254⟩,
  ⟨5020001,5228152⟩,
  ⟨5018863,5227053⟩,
  ⟨5017728,5225957⟩,
  ⟨5016595,5224863⟩,
  ⟨5015466,5223773⟩,
  ⟨5014340,5222686⟩,
  ⟨5013217,5221602⟩,
  ⟨5012097,5220521⟩,
  ⟨5010980,5219442⟩,
  ⟨5009866,5218367⟩,
  ⟨5008755,5217294⟩,
  ⟨5007647,5216225⟩,
  ⟨5006542,5215158⟩,
  ⟨5005440,5214094⟩,
  ⟨5004341,5213033⟩,
  ⟨5003245,5211975⟩
]

theorem screenA230300Block00320_00352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00320 screenA230300Boundary00352 screenA230300Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 320 screenA230300Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00352_00384 : List CellEndpoint := [
  ⟨5002151,5210920⟩,
  ⟨5001061,5209867⟩,
  ⟨4999973,5208817⟩,
  ⟨4998888,5207770⟩,
  ⟨4997806,5206726⟩,
  ⟨4996727,5205684⟩,
  ⟨4995651,5204645⟩,
  ⟨4994577,5203609⟩,
  ⟨4993506,5202576⟩,
  ⟨4992438,5201545⟩,
  ⟨4991373,5200517⟩,
  ⟨4990310,5199491⟩,
  ⟨4989250,5198468⟩,
  ⟨4988193,5197448⟩,
  ⟨4987138,5196431⟩,
  ⟨4986086,5195416⟩,
  ⟨4985037,5194403⟩,
  ⟨4983991,5193393⟩,
  ⟨4982947,5192386⟩,
  ⟨4981905,5191381⟩,
  ⟨4980866,5190379⟩,
  ⟨4979830,5189379⟩,
  ⟨4978796,5188382⟩,
  ⟨4977765,5187387⟩,
  ⟨4976737,5186395⟩,
  ⟨4975711,5185405⟩,
  ⟨4974687,5184417⟩,
  ⟨4973666,5183432⟩,
  ⟨4972648,5182450⟩,
  ⟨4971631,5181470⟩,
  ⟨4970618,5180492⟩,
  ⟨4969607,5179517⟩
]

theorem screenA230300Block00352_00384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00352 screenA230300Boundary00384 screenA230300Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 352 screenA230300Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00384_00416 : List CellEndpoint := [
  ⟨4968598,5178544⟩,
  ⟨4967592,5177573⟩,
  ⟨4966588,5176605⟩,
  ⟨4965586,5175639⟩,
  ⟨4964587,5174675⟩,
  ⟨4963591,5173714⟩,
  ⟨4962596,5172755⟩,
  ⟨4961604,5171798⟩,
  ⟨4960615,5170844⟩,
  ⟨4959627,5169891⟩,
  ⟨4958642,5168941⟩,
  ⟨4957660,5167994⟩,
  ⟨4956679,5167048⟩,
  ⟨4955701,5166105⟩,
  ⟨4954725,5165164⟩,
  ⟨4953752,5164225⟩,
  ⟨4952780,5163289⟩,
  ⟨4951811,5162354⟩,
  ⟨4950845,5161422⟩,
  ⟨4949880,5160492⟩,
  ⟨4948918,5159564⟩,
  ⟨4947957,5158638⟩,
  ⟨4946999,5157714⟩,
  ⟨4946044,5156793⟩,
  ⟨4945090,5155873⟩,
  ⟨4944138,5154956⟩,
  ⟨4943189,5154041⟩,
  ⟨4942242,5153128⟩,
  ⟨4941297,5152216⟩,
  ⟨4940354,5151307⟩,
  ⟨4939413,5150400⟩,
  ⟨4938474,5149495⟩
]

theorem screenA230300Block00384_00416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00384 screenA230300Boundary00416 screenA230300Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 384 screenA230300Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00416_00448 : List CellEndpoint := [
  ⟨4937537,5148592⟩,
  ⟨4936603,5147691⟩,
  ⟨4935670,5146792⟩,
  ⟨4934740,5145896⟩,
  ⟨4933811,5145001⟩,
  ⟨4932885,5144108⟩,
  ⟨4931961,5143217⟩,
  ⟨4931038,5142328⟩,
  ⟨4930118,5141441⟩,
  ⟨4929200,5140556⟩,
  ⟨4928283,5139672⟩,
  ⟨4927369,5138791⟩,
  ⟨4926457,5137912⟩,
  ⟨4925546,5137034⟩,
  ⟨4924638,5136159⟩,
  ⟨4923732,5135285⟩,
  ⟨4922827,5134414⟩,
  ⟨4921924,5133544⟩,
  ⟨4921024,5132676⟩,
  ⟨4920125,5131810⟩,
  ⟨4919228,5130945⟩,
  ⟨4918333,5130083⟩,
  ⟨4917440,5129222⟩,
  ⟨4916549,5128364⟩,
  ⟨4915660,5127507⟩,
  ⟨4914772,5126652⟩,
  ⟨4913887,5125798⟩,
  ⟨4913003,5124947⟩,
  ⟨4912121,5124097⟩,
  ⟨4911241,5123249⟩,
  ⟨4910363,5122403⟩,
  ⟨4909486,5121558⟩
]

theorem screenA230300Block00416_00448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00416 screenA230300Boundary00448 screenA230300Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 416 screenA230300Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00448_00480 : List CellEndpoint := [
  ⟨4908611,5120716⟩,
  ⟨4907739,5119875⟩,
  ⟨4906868,5119036⟩,
  ⟨4905998,5118198⟩,
  ⟨4905131,5117362⟩,
  ⟨4904265,5116528⟩,
  ⟨4903401,5115696⟩,
  ⟨4902539,5114866⟩,
  ⟨4901679,5114037⟩,
  ⟨4900820,5113210⟩,
  ⟨4899963,5112384⟩,
  ⟨4899108,5111560⟩,
  ⟨4898254,5110738⟩,
  ⟨4897403,5109918⟩,
  ⟨4896553,5109099⟩,
  ⟨4895704,5108282⟩,
  ⟨4894857,5107466⟩,
  ⟨4894012,5106652⟩,
  ⟨4893169,5105840⟩,
  ⟨4892327,5105029⟩,
  ⟨4891487,5104220⟩,
  ⟨4890649,5103413⟩,
  ⟨4889812,5102607⟩,
  ⟨4888977,5101803⟩,
  ⟨4888144,5101000⟩,
  ⟨4887312,5100199⟩,
  ⟨4886482,5099399⟩,
  ⟨4885653,5098601⟩,
  ⟨4884826,5097805⟩,
  ⟨4884001,5097010⟩,
  ⟨4883177,5096217⟩,
  ⟨4882355,5095425⟩
]

theorem screenA230300Block00448_00480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00448 screenA230300Boundary00480 screenA230300Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 448 screenA230300Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00480_00512 : List CellEndpoint := [
  ⟨4881534,5094635⟩,
  ⟨4880715,5093846⟩,
  ⟨4879898,5093059⟩,
  ⟨4879082,5092274⟩,
  ⟨4878268,5091489⟩,
  ⟨4877455,5090707⟩,
  ⟨4876644,5089926⟩,
  ⟨4875834,5089146⟩,
  ⟨4875026,5088368⟩,
  ⟨4874219,5087591⟩,
  ⟨4873414,5086816⟩,
  ⟨4872611,5086043⟩,
  ⟨4871809,5085270⟩,
  ⟨4871008,5084500⟩,
  ⟨4870209,5083730⟩,
  ⟨4869411,5082962⟩,
  ⟨4868615,5082196⟩,
  ⟨4867821,5081431⟩,
  ⟨4867027,5080667⟩,
  ⟨4866236,5079905⟩,
  ⟨4865446,5079145⟩,
  ⟨4864657,5078385⟩,
  ⟨4863869,5077627⟩,
  ⟨4863084,5076871⟩,
  ⟨4862299,5076116⟩,
  ⟨4861516,5075362⟩,
  ⟨4860735,5074610⟩,
  ⟨4859955,5073859⟩,
  ⟨4859176,5073109⟩,
  ⟨4858398,5072361⟩,
  ⟨4857623,5071614⟩,
  ⟨4856848,5070869⟩
]

theorem screenA230300Block00480_00512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00480 screenA230300Boundary00512 screenA230300Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 480 screenA230300Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows00000_00064 : List CellEndpoint := screenA230300Rows00000_00032++screenA230300Rows00032_00064
theorem screenA230300Block00000_00064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary00064 screenA230300Rows00000_00064 :=
  screenA230300Block00000_00032.append screenA230300Block00032_00064

def screenA230300Rows00064_00128 : List CellEndpoint := screenA230300Rows00064_00096++screenA230300Rows00096_00128
theorem screenA230300Block00064_00128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00064 screenA230300Boundary00128 screenA230300Rows00064_00128 :=
  screenA230300Block00064_00096.append screenA230300Block00096_00128

def screenA230300Rows00000_00128 : List CellEndpoint := screenA230300Rows00000_00064++screenA230300Rows00064_00128
theorem screenA230300Block00000_00128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary00128 screenA230300Rows00000_00128 :=
  screenA230300Block00000_00064.append screenA230300Block00064_00128

def screenA230300Rows00128_00192 : List CellEndpoint := screenA230300Rows00128_00160++screenA230300Rows00160_00192
theorem screenA230300Block00128_00192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00128 screenA230300Boundary00192 screenA230300Rows00128_00192 :=
  screenA230300Block00128_00160.append screenA230300Block00160_00192

def screenA230300Rows00192_00256 : List CellEndpoint := screenA230300Rows00192_00224++screenA230300Rows00224_00256
theorem screenA230300Block00192_00256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00192 screenA230300Boundary00256 screenA230300Rows00192_00256 :=
  screenA230300Block00192_00224.append screenA230300Block00224_00256

def screenA230300Rows00128_00256 : List CellEndpoint := screenA230300Rows00128_00192++screenA230300Rows00192_00256
theorem screenA230300Block00128_00256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00128 screenA230300Boundary00256 screenA230300Rows00128_00256 :=
  screenA230300Block00128_00192.append screenA230300Block00192_00256

def screenA230300Rows00000_00256 : List CellEndpoint := screenA230300Rows00000_00128++screenA230300Rows00128_00256
theorem screenA230300Block00000_00256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary00256 screenA230300Rows00000_00256 :=
  screenA230300Block00000_00128.append screenA230300Block00128_00256

def screenA230300Rows00256_00320 : List CellEndpoint := screenA230300Rows00256_00288++screenA230300Rows00288_00320
theorem screenA230300Block00256_00320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00256 screenA230300Boundary00320 screenA230300Rows00256_00320 :=
  screenA230300Block00256_00288.append screenA230300Block00288_00320

def screenA230300Rows00320_00384 : List CellEndpoint := screenA230300Rows00320_00352++screenA230300Rows00352_00384
theorem screenA230300Block00320_00384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00320 screenA230300Boundary00384 screenA230300Rows00320_00384 :=
  screenA230300Block00320_00352.append screenA230300Block00352_00384

def screenA230300Rows00256_00384 : List CellEndpoint := screenA230300Rows00256_00320++screenA230300Rows00320_00384
theorem screenA230300Block00256_00384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00256 screenA230300Boundary00384 screenA230300Rows00256_00384 :=
  screenA230300Block00256_00320.append screenA230300Block00320_00384

def screenA230300Rows00384_00448 : List CellEndpoint := screenA230300Rows00384_00416++screenA230300Rows00416_00448
theorem screenA230300Block00384_00448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00384 screenA230300Boundary00448 screenA230300Rows00384_00448 :=
  screenA230300Block00384_00416.append screenA230300Block00416_00448

def screenA230300Rows00448_00512 : List CellEndpoint := screenA230300Rows00448_00480++screenA230300Rows00480_00512
theorem screenA230300Block00448_00512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00448 screenA230300Boundary00512 screenA230300Rows00448_00512 :=
  screenA230300Block00448_00480.append screenA230300Block00480_00512

def screenA230300Rows00384_00512 : List CellEndpoint := screenA230300Rows00384_00448++screenA230300Rows00448_00512
theorem screenA230300Block00384_00512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00384 screenA230300Boundary00512 screenA230300Rows00384_00512 :=
  screenA230300Block00384_00448.append screenA230300Block00448_00512

def screenA230300Rows00256_00512 : List CellEndpoint := screenA230300Rows00256_00384++screenA230300Rows00384_00512
theorem screenA230300Block00256_00512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00256 screenA230300Boundary00512 screenA230300Rows00256_00512 :=
  screenA230300Block00256_00384.append screenA230300Block00384_00512

def screenA230300Rows00000_00512 : List CellEndpoint := screenA230300Rows00000_00256++screenA230300Rows00256_00512
theorem screenA230300Block00000_00512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary00512 screenA230300Rows00000_00512 :=
  screenA230300Block00000_00256.append screenA230300Block00256_00512

end V8.RealModel.ScreenGrid
