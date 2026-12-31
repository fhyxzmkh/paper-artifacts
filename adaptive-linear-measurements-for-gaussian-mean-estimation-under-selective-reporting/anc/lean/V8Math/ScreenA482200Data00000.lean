import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows00000_00032 : List CellEndpoint := [
  ⟨7029243,8000000⟩,
  ⟨6833163,7180973⟩,
  ⟨6715914,6988992⟩,
  ⟨6631519,6874300⟩,
  ⟨6565341,6791795⟩,
  ⟨6510791,6727130⟩,
  ⟨6464326,6673849⟩,
  ⟨6423816,6628479⟩,
  ⟨6387880,6588937⟩,
  ⟨6355569,6553868⟩,
  ⟨6326205,6522344⟩,
  ⟨6299283,6493702⟩,
  ⟨6274421,6467447⟩,
  ⟨6251317,6443205⟩,
  ⟨6229735,6420682⟩,
  ⟨6209481,6399646⟩,
  ⟨6190398,6379907⟩,
  ⟨6172354,6361313⟩,
  ⟨6155240,6343733⟩,
  ⟨6138962,6327062⟩,
  ⟨6123440,6311207⟩,
  ⟨6108605,6296090⟩,
  ⟨6094398,6281645⟩,
  ⟨6080766,6267812⟩,
  ⟨6067663,6254540⟩,
  ⟨6055048,6241785⟩,
  ⟨6042886,6229507⟩,
  ⟨6031145,6217670⟩,
  ⟨6019794,6206244⟩,
  ⟨6008810,6195199⟩,
  ⟨5998167,6184511⟩,
  ⟨5987845,6174157⟩
]

theorem screenA482200Block00000_00032 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary00032 screenA482200Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 0 screenA482200Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00032_00064 : List CellEndpoint := [
  ⟨5977824,6164116⟩,
  ⟨5968088,6154369⟩,
  ⟨5958619,6144898⟩,
  ⟨5949403,6135689⟩,
  ⟨5940427,6126727⟩,
  ⟨5931678,6117998⟩,
  ⟨5923144,6109491⟩,
  ⟨5914815,6101194⟩,
  ⟨5906681,6093097⟩,
  ⟨5898732,6085189⟩,
  ⟨5890961,6077463⟩,
  ⟨5883359,6069910⟩,
  ⟨5875919,6062521⟩,
  ⟨5868634,6055291⟩,
  ⟨5861497,6048211⟩,
  ⟨5854503,6041276⟩,
  ⟨5847645,6034480⟩,
  ⟨5840918,6027816⟩,
  ⟨5834317,6021281⟩,
  ⟨5827838,6014868⟩,
  ⟨5821475,6008574⟩,
  ⟨5815225,6002393⟩,
  ⟨5809083,5996322⟩,
  ⟨5803046,5990357⟩,
  ⟨5797110,5984493⟩,
  ⟨5791272,5978729⟩,
  ⟨5785528,5973059⟩,
  ⟨5779875,5967481⟩,
  ⟨5774311,5961992⟩,
  ⟨5768832,5956589⟩,
  ⟨5763436,5951270⟩,
  ⟨5758120,5946031⟩
]

theorem screenA482200Block00032_00064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00032 screenA482200Boundary00064 screenA482200Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 32 screenA482200Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00064_00096 : List CellEndpoint := [
  ⟨5752882,5940870⟩,
  ⟨5747720,5935786⟩,
  ⟨5742631,5930775⟩,
  ⟨5737613,5925835⟩,
  ⟨5732665,5920964⟩,
  ⟨5727783,5916161⟩,
  ⟨5722968,5911424⟩,
  ⟨5718215,5906750⟩,
  ⟨5713525,5902138⟩,
  ⟨5708895,5897586⟩,
  ⟨5704323,5893093⟩,
  ⟨5699809,5888658⟩,
  ⟨5695350,5884277⟩,
  ⟨5690946,5879951⟩,
  ⟨5686594,5875678⟩,
  ⟨5682294,5871456⟩,
  ⟨5678045,5867285⟩,
  ⟨5673845,5863163⟩,
  ⟨5669692,5859088⟩,
  ⟨5665587,5855061⟩,
  ⟨5661528,5851079⟩,
  ⟨5657513,5847141⟩,
  ⟨5653542,5843248⟩,
  ⟨5649614,5839396⟩,
  ⟨5645728,5835587⟩,
  ⟨5641882,5831818⟩,
  ⟨5638077,5828089⟩,
  ⟨5634311,5824399⟩,
  ⟨5630583,5820747⟩,
  ⟨5626893,5817132⟩,
  ⟨5623239,5813554⟩,
  ⟨5619622,5810012⟩
]

theorem screenA482200Block00064_00096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00064 screenA482200Boundary00096 screenA482200Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 64 screenA482200Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00096_00128 : List CellEndpoint := [
  ⟨5616040,5806505⟩,
  ⟨5612493,5803032⟩,
  ⟨5608979,5799593⟩,
  ⟨5605499,5796187⟩,
  ⟨5602051,5792813⟩,
  ⟨5598636,5789472⟩,
  ⟨5595252,5786161⟩,
  ⟨5591898,5782880⟩,
  ⟨5588575,5779630⟩,
  ⟨5585281,5776409⟩,
  ⟨5582017,5773217⟩,
  ⟨5578781,5770053⟩,
  ⟨5575573,5766917⟩,
  ⟨5572393,5763809⟩,
  ⟨5569240,5760727⟩,
  ⟨5566114,5757671⟩,
  ⟨5563013,5754642⟩,
  ⟨5559939,5751638⟩,
  ⟨5556889,5748658⟩,
  ⟨5553865,5745704⟩,
  ⟨5550865,5742773⟩,
  ⟨5547889,5739867⟩,
  ⟨5544936,5736983⟩,
  ⟨5542007,5734123⟩,
  ⟨5539101,5731285⟩,
  ⟨5536217,5728470⟩,
  ⟨5533355,5725676⟩,
  ⟨5530515,5722904⟩,
  ⟨5527697,5720153⟩,
  ⟨5524900,5717423⟩,
  ⟨5522123,5714714⟩,
  ⟨5519367,5712024⟩
]

theorem screenA482200Block00096_00128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00096 screenA482200Boundary00128 screenA482200Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 96 screenA482200Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00128_00160 : List CellEndpoint := [
  ⟨5516631,5709355⟩,
  ⟨5513915,5706705⟩,
  ⟨5511219,5704075⟩,
  ⟨5508541,5701463⟩,
  ⟨5505883,5698871⟩,
  ⟨5503244,5696296⟩,
  ⟨5500623,5693740⟩,
  ⟨5498020,5691202⟩,
  ⟨5495435,5688682⟩,
  ⟨5492868,5686179⟩,
  ⟨5490318,5683693⟩,
  ⟨5487785,5681224⟩,
  ⟨5485269,5678772⟩,
  ⟨5482770,5676336⟩,
  ⟨5480288,5673917⟩,
  ⟨5477821,5671513⟩,
  ⟨5475371,5669125⟩,
  ⟨5472936,5666753⟩,
  ⟨5470518,5664396⟩,
  ⟨5468114,5662055⟩,
  ⟨5465726,5659728⟩,
  ⟨5463353,5657416⟩,
  ⟨5460994,5655119⟩,
  ⟨5458650,5652836⟩,
  ⟨5456321,5650568⟩,
  ⟨5454006,5648313⟩,
  ⟨5451705,5646072⟩,
  ⟨5449417,5643845⟩,
  ⟨5447144,5641631⟩,
  ⟨5444884,5639431⟩,
  ⟨5442637,5637244⟩,
  ⟨5440404,5635070⟩
]

theorem screenA482200Block00128_00160 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00128 screenA482200Boundary00160 screenA482200Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 128 screenA482200Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00160_00192 : List CellEndpoint := [
  ⟨5438184,5632909⟩,
  ⟨5435976,5630760⟩,
  ⟨5433782,5628624⟩,
  ⟨5431600,5626500⟩,
  ⟨5429430,5624389⟩,
  ⟨5427273,5622289⟩,
  ⟨5425128,5620202⟩,
  ⟨5422995,5618126⟩,
  ⟨5420873,5616063⟩,
  ⟨5418764,5614010⟩,
  ⟨5416666,5611969⟩,
  ⟨5414580,5609939⟩,
  ⟨5412505,5607921⟩,
  ⟨5410441,5605913⟩,
  ⟨5408388,5603917⟩,
  ⟨5406346,5601931⟩,
  ⟨5404315,5599956⟩,
  ⟨5402295,5597991⟩,
  ⟨5400285,5596037⟩,
  ⟨5398286,5594093⟩,
  ⟨5396298,5592159⟩,
  ⟨5394319,5590236⟩,
  ⟨5392351,5588322⟩,
  ⟨5390393,5586418⟩,
  ⟨5388444,5584524⟩,
  ⟨5386506,5582640⟩,
  ⟨5384577,5580765⟩,
  ⟨5382658,5578900⟩,
  ⟨5380749,5577044⟩,
  ⟨5378849,5575197⟩,
  ⟨5376958,5573359⟩,
  ⟨5375077,5571531⟩
]

theorem screenA482200Block00160_00192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00160 screenA482200Boundary00192 screenA482200Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 160 screenA482200Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00192_00224 : List CellEndpoint := [
  ⟨5373204,5569711⟩,
  ⟨5371341,5567901⟩,
  ⟨5369487,5566099⟩,
  ⟨5367641,5564306⟩,
  ⟨5365805,5562522⟩,
  ⟨5363977,5560746⟩,
  ⟨5362158,5558978⟩,
  ⟨5360347,5557219⟩,
  ⟨5358545,5555469⟩,
  ⟨5356751,5553726⟩,
  ⟨5354965,5551992⟩,
  ⟨5353188,5550265⟩,
  ⟨5351419,5548547⟩,
  ⟨5349658,5546837⟩,
  ⟨5347905,5545134⟩,
  ⟨5346159,5543439⟩,
  ⟨5344422,5541752⟩,
  ⟨5342692,5540072⟩,
  ⟨5340970,5538400⟩,
  ⟨5339256,5536736⟩,
  ⟨5337549,5535079⟩,
  ⟨5335850,5533429⟩,
  ⟨5334158,5531786⟩,
  ⟨5332474,5530151⟩,
  ⟨5330796,5528523⟩,
  ⟨5329126,5526901⟩,
  ⟨5327464,5525287⟩,
  ⟨5325808,5523680⟩,
  ⟨5324159,5522080⟩,
  ⟨5322517,5520486⟩,
  ⟨5320883,5518900⟩,
  ⟨5319255,5517320⟩
]

theorem screenA482200Block00192_00224 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00192 screenA482200Boundary00224 screenA482200Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 192 screenA482200Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00224_00256 : List CellEndpoint := [
  ⟨5317633,5515746⟩,
  ⟨5316019,5514179⟩,
  ⟨5314411,5512619⟩,
  ⟨5312810,5511065⟩,
  ⟨5311215,5509518⟩,
  ⟨5309627,5507977⟩,
  ⟨5308045,5506442⟩,
  ⟨5306470,5504914⟩,
  ⟨5304901,5503392⟩,
  ⟨5303338,5501876⟩,
  ⟨5301782,5500366⟩,
  ⟨5300232,5498862⟩,
  ⟨5298687,5497364⟩,
  ⟨5297149,5495872⟩,
  ⟨5295617,5494386⟩,
  ⟨5294091,5492905⟩,
  ⟨5292571,5491431⟩,
  ⟨5291057,5489962⟩,
  ⟨5289549,5488500⟩,
  ⟨5288046,5487042⟩,
  ⟨5286549,5485591⟩,
  ⟨5285058,5484145⟩,
  ⟨5283573,5482704⟩,
  ⟨5282093,5481269⟩,
  ⟨5280618,5479839⟩,
  ⟨5279150,5478415⟩,
  ⟨5277686,5476996⟩,
  ⟨5276229,5475583⟩,
  ⟨5274776,5474175⟩,
  ⟨5273329,5472772⟩,
  ⟨5271887,5471374⟩,
  ⟨5270451,5469981⟩
]

theorem screenA482200Block00224_00256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00224 screenA482200Boundary00256 screenA482200Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 224 screenA482200Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00256_00288 : List CellEndpoint := [
  ⟨5269019,5468594⟩,
  ⟨5267593,5467211⟩,
  ⟨5266172,5465834⟩,
  ⟨5264757,5464461⟩,
  ⟨5263346,5463094⟩,
  ⟨5261940,5461731⟩,
  ⟨5260540,5460374⟩,
  ⟨5259144,5459021⟩,
  ⟨5257753,5457673⟩,
  ⟨5256367,5456330⟩,
  ⟨5254986,5454992⟩,
  ⟨5253610,5453658⟩,
  ⟨5252239,5452329⟩,
  ⟨5250872,5451004⟩,
  ⟨5249510,5449685⟩,
  ⟨5248153,5448370⟩,
  ⟨5246800,5447059⟩,
  ⟨5245452,5445753⟩,
  ⟨5244109,5444451⟩,
  ⟨5242770,5443154⟩,
  ⟨5241436,5441861⟩,
  ⟨5240106,5440573⟩,
  ⟨5238780,5439289⟩,
  ⟨5237460,5438009⟩,
  ⟨5236143,5436734⟩,
  ⟨5234831,5435463⟩,
  ⟨5233523,5434196⟩,
  ⟨5232220,5432933⟩,
  ⟨5230920,5431675⟩,
  ⟨5229625,5430420⟩,
  ⟨5228335,5429170⟩,
  ⟨5227048,5427924⟩
]

theorem screenA482200Block00256_00288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00256 screenA482200Boundary00288 screenA482200Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 256 screenA482200Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00288_00320 : List CellEndpoint := [
  ⟨5225766,5426682⟩,
  ⟨5224487,5425444⟩,
  ⟨5223213,5424210⟩,
  ⟨5221943,5422980⟩,
  ⟨5220677,5421754⟩,
  ⟨5219415,5420531⟩,
  ⟨5218157,5419313⟩,
  ⟨5216903,5418099⟩,
  ⟨5215653,5416888⟩,
  ⟨5214407,5415682⟩,
  ⟨5213164,5414479⟩,
  ⟨5211926,5413280⟩,
  ⟨5210692,5412084⟩,
  ⟨5209461,5410893⟩,
  ⟨5208234,5409705⟩,
  ⟨5207011,5408521⟩,
  ⟨5205791,5407340⟩,
  ⟨5204576,5406163⟩,
  ⟨5203364,5404990⟩,
  ⟨5202155,5403820⟩,
  ⟨5200951,5402654⟩,
  ⟨5199750,5401491⟩,
  ⟨5198552,5400332⟩,
  ⟨5197359,5399177⟩,
  ⟨5196168,5398025⟩,
  ⟨5194982,5396876⟩,
  ⟨5193798,5395731⟩,
  ⟨5192619,5394589⟩,
  ⟨5191443,5393451⟩,
  ⟨5190270,5392316⟩,
  ⟨5189100,5391184⟩,
  ⟨5187935,5390056⟩
]

theorem screenA482200Block00288_00320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00288 screenA482200Boundary00320 screenA482200Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 288 screenA482200Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00320_00352 : List CellEndpoint := [
  ⟨5186772,5388930⟩,
  ⟨5185613,5387809⟩,
  ⟨5184457,5386690⟩,
  ⟨5183305,5385575⟩,
  ⟨5182156,5384463⟩,
  ⟨5181010,5383354⟩,
  ⟨5179867,5382249⟩,
  ⟨5178728,5381146⟩,
  ⟨5177592,5380047⟩,
  ⟨5176459,5378951⟩,
  ⟨5175329,5377858⟩,
  ⟨5174203,5376768⟩,
  ⟨5173079,5375681⟩,
  ⟨5171959,5374597⟩,
  ⟨5170842,5373517⟩,
  ⟨5169728,5372439⟩,
  ⟨5168617,5371364⟩,
  ⟨5167509,5370292⟩,
  ⟨5166405,5369224⟩,
  ⟨5165303,5368158⟩,
  ⟨5164204,5367095⟩,
  ⟨5163109,5366035⟩,
  ⟨5162016,5364978⟩,
  ⟨5160926,5363924⟩,
  ⟨5159839,5362873⟩,
  ⟨5158755,5361825⟩,
  ⟨5157674,5360779⟩,
  ⟨5156596,5359736⟩,
  ⟨5155521,5358696⟩,
  ⟨5154449,5357659⟩,
  ⟨5153379,5356625⟩,
  ⟨5152313,5355593⟩
]

theorem screenA482200Block00320_00352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00320 screenA482200Boundary00352 screenA482200Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 320 screenA482200Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00352_00384 : List CellEndpoint := [
  ⟨5151249,5354565⟩,
  ⟨5150188,5353539⟩,
  ⟨5149130,5352515⟩,
  ⟨5148074,5351495⟩,
  ⟨5147022,5350477⟩,
  ⟨5145972,5349461⟩,
  ⟨5144924,5348449⟩,
  ⟨5143880,5347439⟩,
  ⟨5142838,5346431⟩,
  ⟨5141799,5345427⟩,
  ⟨5140763,5344425⟩,
  ⟨5139729,5343425⟩,
  ⟨5138698,5342428⟩,
  ⟨5137669,5341434⟩,
  ⟨5136643,5340442⟩,
  ⟨5135620,5339452⟩,
  ⟨5134599,5338466⟩,
  ⟨5133581,5337481⟩,
  ⟨5132566,5336500⟩,
  ⟨5131553,5335520⟩,
  ⟨5130542,5334543⟩,
  ⟨5129534,5333569⟩,
  ⟨5128529,5332597⟩,
  ⟨5127526,5331628⟩,
  ⟨5126525,5330660⟩,
  ⟨5125527,5329696⟩,
  ⟨5124532,5328733⟩,
  ⟨5123538,5327773⟩,
  ⟨5122548,5326816⟩,
  ⟨5121559,5325861⟩,
  ⟨5120574,5324908⟩,
  ⟨5119590,5323957⟩
]

theorem screenA482200Block00352_00384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00352 screenA482200Boundary00384 screenA482200Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 352 screenA482200Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00384_00416 : List CellEndpoint := [
  ⟨5118609,5323009⟩,
  ⟨5117630,5322063⟩,
  ⟨5116654,5321120⟩,
  ⟨5115680,5320178⟩,
  ⟨5114708,5319239⟩,
  ⟨5113739,5318302⟩,
  ⟨5112772,5317368⟩,
  ⟨5111807,5316436⟩,
  ⟨5110845,5315506⟩,
  ⟨5109884,5314578⟩,
  ⟨5108926,5313652⟩,
  ⟨5107971,5312729⟩,
  ⟨5107017,5311807⟩,
  ⟨5106066,5310888⟩,
  ⟨5105117,5309971⟩,
  ⟨5104170,5309056⟩,
  ⟨5103226,5308144⟩,
  ⟨5102283,5307233⟩,
  ⟨5101343,5306325⟩,
  ⟨5100405,5305419⟩,
  ⟨5099469,5304515⟩,
  ⟨5098536,5303612⟩,
  ⟨5097604,5302712⟩,
  ⟨5096675,5301815⟩,
  ⟨5095747,5300919⟩,
  ⟨5094822,5300025⟩,
  ⟨5093899,5299133⟩,
  ⟨5092978,5298243⟩,
  ⟨5092059,5297356⟩,
  ⟨5091142,5296470⟩,
  ⟨5090227,5295586⟩,
  ⟨5089314,5294705⟩
]

theorem screenA482200Block00384_00416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00384 screenA482200Boundary00416 screenA482200Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 384 screenA482200Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00416_00448 : List CellEndpoint := [
  ⟨5088404,5293825⟩,
  ⟨5087495,5292947⟩,
  ⟨5086588,5292071⟩,
  ⟨5085684,5291197⟩,
  ⟨5084781,5290326⟩,
  ⟨5083880,5289456⟩,
  ⟨5082982,5288588⟩,
  ⟨5082085,5287722⟩,
  ⟨5081190,5286857⟩,
  ⟨5080297,5285995⟩,
  ⟨5079406,5285135⟩,
  ⟨5078517,5284276⟩,
  ⟨5077630,5283420⟩,
  ⟨5076745,5282565⟩,
  ⟨5075862,5281712⟩,
  ⟨5074981,5280861⟩,
  ⟨5074102,5280012⟩,
  ⟨5073224,5279164⟩,
  ⟨5072348,5278319⟩,
  ⟨5071475,5277475⟩,
  ⟨5070603,5276633⟩,
  ⟨5069733,5275793⟩,
  ⟨5068865,5274955⟩,
  ⟨5067998,5274118⟩,
  ⟨5067134,5273284⟩,
  ⟨5066271,5272451⟩,
  ⟨5065410,5271620⟩,
  ⟨5064551,5270790⟩,
  ⟨5063694,5269962⟩,
  ⟨5062838,5269137⟩,
  ⟨5061985,5268312⟩,
  ⟨5061133,5267490⟩
]

theorem screenA482200Block00416_00448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00416 screenA482200Boundary00448 screenA482200Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 416 screenA482200Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00448_00480 : List CellEndpoint := [
  ⟨5060283,5266669⟩,
  ⟨5059434,5265850⟩,
  ⟨5058588,5265033⟩,
  ⟨5057743,5264217⟩,
  ⟨5056899,5263403⟩,
  ⟨5056058,5262591⟩,
  ⟨5055218,5261780⟩,
  ⟨5054380,5260971⟩,
  ⟨5053544,5260164⟩,
  ⟨5052709,5259358⟩,
  ⟨5051876,5258554⟩,
  ⟨5051045,5257752⟩,
  ⟨5050216,5256951⟩,
  ⟨5049388,5256152⟩,
  ⟨5048562,5255355⟩,
  ⟨5047737,5254559⟩,
  ⟨5046914,5253764⟩,
  ⟨5046093,5252972⟩,
  ⟨5045273,5252181⟩,
  ⟨5044455,5251391⟩,
  ⟨5043639,5250603⟩,
  ⟨5042824,5249817⟩,
  ⟨5042011,5249032⟩,
  ⟨5041199,5248249⟩,
  ⟨5040389,5247467⟩,
  ⟨5039581,5246687⟩,
  ⟨5038774,5245909⟩,
  ⟨5037969,5245132⟩,
  ⟨5037165,5244356⟩,
  ⟨5036363,5243582⟩,
  ⟨5035563,5242809⟩,
  ⟨5034764,5242038⟩
]

theorem screenA482200Block00448_00480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00448 screenA482200Boundary00480 screenA482200Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 448 screenA482200Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00480_00512 : List CellEndpoint := [
  ⟨5033966,5241269⟩,
  ⟨5033171,5240501⟩,
  ⟨5032376,5239735⟩,
  ⟨5031583,5238970⟩,
  ⟨5030792,5238206⟩,
  ⟨5030002,5237444⟩,
  ⟨5029214,5236683⟩,
  ⟨5028427,5235924⟩,
  ⟨5027642,5235167⟩,
  ⟨5026858,5234410⟩,
  ⟨5026076,5233656⟩,
  ⟨5025295,5232902⟩,
  ⟨5024516,5232150⟩,
  ⟨5023738,5231400⟩,
  ⟨5022961,5230651⟩,
  ⟨5022186,5229903⟩,
  ⟨5021413,5229157⟩,
  ⟨5020641,5228412⟩,
  ⟨5019870,5227668⟩,
  ⟨5019101,5226926⟩,
  ⟨5018333,5226186⟩,
  ⟨5017567,5225446⟩,
  ⟨5016802,5224709⟩,
  ⟨5016038,5223972⟩,
  ⟨5015276,5223237⟩,
  ⟨5014515,5222503⟩,
  ⟨5013756,5221771⟩,
  ⟨5012998,5221039⟩,
  ⟨5012242,5220310⟩,
  ⟨5011486,5219581⟩,
  ⟨5010733,5218854⟩,
  ⟨5009980,5218128⟩
]

theorem screenA482200Block00480_00512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00480 screenA482200Boundary00512 screenA482200Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 480 screenA482200Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00000_00064 : List CellEndpoint := screenA482200Rows00000_00032++screenA482200Rows00032_00064
theorem screenA482200Block00000_00064 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary00064 screenA482200Rows00000_00064 :=
  screenA482200Block00000_00032.append screenA482200Block00032_00064

def screenA482200Rows00064_00128 : List CellEndpoint := screenA482200Rows00064_00096++screenA482200Rows00096_00128
theorem screenA482200Block00064_00128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00064 screenA482200Boundary00128 screenA482200Rows00064_00128 :=
  screenA482200Block00064_00096.append screenA482200Block00096_00128

def screenA482200Rows00000_00128 : List CellEndpoint := screenA482200Rows00000_00064++screenA482200Rows00064_00128
theorem screenA482200Block00000_00128 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary00128 screenA482200Rows00000_00128 :=
  screenA482200Block00000_00064.append screenA482200Block00064_00128

def screenA482200Rows00128_00192 : List CellEndpoint := screenA482200Rows00128_00160++screenA482200Rows00160_00192
theorem screenA482200Block00128_00192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00128 screenA482200Boundary00192 screenA482200Rows00128_00192 :=
  screenA482200Block00128_00160.append screenA482200Block00160_00192

def screenA482200Rows00192_00256 : List CellEndpoint := screenA482200Rows00192_00224++screenA482200Rows00224_00256
theorem screenA482200Block00192_00256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00192 screenA482200Boundary00256 screenA482200Rows00192_00256 :=
  screenA482200Block00192_00224.append screenA482200Block00224_00256

def screenA482200Rows00128_00256 : List CellEndpoint := screenA482200Rows00128_00192++screenA482200Rows00192_00256
theorem screenA482200Block00128_00256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00128 screenA482200Boundary00256 screenA482200Rows00128_00256 :=
  screenA482200Block00128_00192.append screenA482200Block00192_00256

def screenA482200Rows00000_00256 : List CellEndpoint := screenA482200Rows00000_00128++screenA482200Rows00128_00256
theorem screenA482200Block00000_00256 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary00256 screenA482200Rows00000_00256 :=
  screenA482200Block00000_00128.append screenA482200Block00128_00256

def screenA482200Rows00256_00320 : List CellEndpoint := screenA482200Rows00256_00288++screenA482200Rows00288_00320
theorem screenA482200Block00256_00320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00256 screenA482200Boundary00320 screenA482200Rows00256_00320 :=
  screenA482200Block00256_00288.append screenA482200Block00288_00320

def screenA482200Rows00320_00384 : List CellEndpoint := screenA482200Rows00320_00352++screenA482200Rows00352_00384
theorem screenA482200Block00320_00384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00320 screenA482200Boundary00384 screenA482200Rows00320_00384 :=
  screenA482200Block00320_00352.append screenA482200Block00352_00384

def screenA482200Rows00256_00384 : List CellEndpoint := screenA482200Rows00256_00320++screenA482200Rows00320_00384
theorem screenA482200Block00256_00384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00256 screenA482200Boundary00384 screenA482200Rows00256_00384 :=
  screenA482200Block00256_00320.append screenA482200Block00320_00384

def screenA482200Rows00384_00448 : List CellEndpoint := screenA482200Rows00384_00416++screenA482200Rows00416_00448
theorem screenA482200Block00384_00448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00384 screenA482200Boundary00448 screenA482200Rows00384_00448 :=
  screenA482200Block00384_00416.append screenA482200Block00416_00448

def screenA482200Rows00448_00512 : List CellEndpoint := screenA482200Rows00448_00480++screenA482200Rows00480_00512
theorem screenA482200Block00448_00512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00448 screenA482200Boundary00512 screenA482200Rows00448_00512 :=
  screenA482200Block00448_00480.append screenA482200Block00480_00512

def screenA482200Rows00384_00512 : List CellEndpoint := screenA482200Rows00384_00448++screenA482200Rows00448_00512
theorem screenA482200Block00384_00512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00384 screenA482200Boundary00512 screenA482200Rows00384_00512 :=
  screenA482200Block00384_00448.append screenA482200Block00448_00512

def screenA482200Rows00256_00512 : List CellEndpoint := screenA482200Rows00256_00384++screenA482200Rows00384_00512
theorem screenA482200Block00256_00512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00256 screenA482200Boundary00512 screenA482200Rows00256_00512 :=
  screenA482200Block00256_00384.append screenA482200Block00384_00512

def screenA482200Rows00000_00512 : List CellEndpoint := screenA482200Rows00000_00256++screenA482200Rows00256_00512
theorem screenA482200Block00000_00512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary00512 screenA482200Rows00000_00512 :=
  screenA482200Block00000_00256.append screenA482200Block00256_00512

end V8.RealModel.ScreenGrid
