import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows00000_00032 : List CellEndpoint := [
  ⟨7047003,8000000⟩,
  ⟨6851411,7198372⟩,
  ⟨6734468,7006850⟩,
  ⟨6650298,6892443⟩,
  ⟨6584301,6810150⟩,
  ⟨6529903,6745654⟩,
  ⟨6483569,6692514⟩,
  ⟨6443175,6647267⟩,
  ⟨6407342,6607832⟩,
  ⟨6375126,6572859⟩,
  ⟨6345848,6541424⟩,
  ⟨6319007,6512862⟩,
  ⟨6294218,6486681⟩,
  ⟨6271184,6462508⟩,
  ⟨6249667,6440050⟩,
  ⟨6229475,6419074⟩,
  ⟨6210451,6399393⟩,
  ⟨6192463,6380853⟩,
  ⟨6175402,6363325⟩,
  ⟨6159175,6346703⟩,
  ⟨6143702,6330895⟩,
  ⟨6128914,6315823⟩,
  ⟨6114751,6301421⟩,
  ⟨6101162,6287629⟩,
  ⟨6088101,6274398⟩,
  ⟨6075527,6261681⟩,
  ⟨6063404,6249440⟩,
  ⟨6051700,6237640⟩,
  ⟨6040387,6226248⟩,
  ⟨6029438,6215237⟩,
  ⟨6018830,6204582⟩,
  ⟨6008541,6194260⟩
]

theorem screenB541500Block00000_00032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary00032 screenB541500Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 0 screenB541500Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00032_00064 : List CellEndpoint := [
  ⟨5998554,6184250⟩,
  ⟨5988849,6174533⟩,
  ⟨5979412,6165093⟩,
  ⟨5970226,6155912⟩,
  ⟨5961280,6146978⟩,
  ⟨5952560,6138277⟩,
  ⟨5944054,6129797⟩,
  ⟨5935753,6121526⟩,
  ⟨5927646,6113454⟩,
  ⟨5919725,6105572⟩,
  ⟨5911980,6097870⟩,
  ⟨5904404,6090341⟩,
  ⟨5896989,6082976⟩,
  ⟨5889729,6075769⟩,
  ⟨5882616,6068712⟩,
  ⟨5875645,6061799⟩,
  ⟨5868811,6055024⟩,
  ⟨5862107,6048383⟩,
  ⟨5855529,6041868⟩,
  ⟨5849072,6035477⟩,
  ⟨5842731,6029203⟩,
  ⟨5836502,6023042⟩,
  ⟨5830382,6016991⟩,
  ⟨5824366,6011045⟩,
  ⟨5818450,6005201⟩,
  ⟨5812632,5999455⟩,
  ⟨5806908,5993804⟩,
  ⟨5801275,5988245⟩,
  ⟨5795731,5982774⟩,
  ⟨5790271,5977389⟩,
  ⟨5784894,5972087⟩,
  ⟨5779597,5966865⟩
]

theorem screenB541500Block00032_00064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00032 screenB541500Boundary00064 screenB541500Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 32 screenB541500Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00064_00096 : List CellEndpoint := [
  ⟨5774377,5961722⟩,
  ⟨5769233,5956654⟩,
  ⟨5764162,5951660⟩,
  ⟨5759162,5946736⟩,
  ⟨5754231,5941882⟩,
  ⟨5749367,5937095⟩,
  ⟨5744569,5932374⟩,
  ⟨5739833,5927716⟩,
  ⟨5735160,5923119⟩,
  ⟨5730546,5918583⟩,
  ⟨5725991,5914105⟩,
  ⟨5721493,5909684⟩,
  ⟨5717050,5905319⟩,
  ⟨5712661,5901007⟩,
  ⟨5708326,5896749⟩,
  ⟨5704041,5892541⟩,
  ⟨5699807,5888384⟩,
  ⟨5695622,5884276⟩,
  ⟨5691485,5880215⟩,
  ⟨5687395,5876201⟩,
  ⟨5683350,5872233⟩,
  ⟨5679350,5868309⟩,
  ⟨5675393,5864429⟩,
  ⟨5671479,5860591⟩,
  ⟨5667607,5856794⟩,
  ⟨5663776,5853038⟩,
  ⟨5659984,5849322⟩,
  ⟨5656232,5845645⟩,
  ⟨5652518,5842005⟩,
  ⟨5648841,5838403⟩,
  ⟨5645202,5834838⟩,
  ⟨5641597,5831308⟩
]

theorem screenB541500Block00064_00096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00064 screenB541500Boundary00096 screenB541500Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 64 screenB541500Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00096_00128 : List CellEndpoint := [
  ⟨5638029,5827813⟩,
  ⟨5634494,5824352⟩,
  ⟨5630994,5820925⟩,
  ⟨5627527,5817531⟩,
  ⟨5624092,5814169⟩,
  ⟨5620689,5810838⟩,
  ⟨5617317,5807539⟩,
  ⟨5613976,5804270⟩,
  ⟨5610665,5801031⟩,
  ⟨5607384,5797822⟩,
  ⟨5604132,5794641⟩,
  ⟨5600908,5791488⟩,
  ⟨5597712,5788363⟩,
  ⟨5594544,5785265⟩,
  ⟨5591403,5782194⟩,
  ⟨5588288,5779150⟩,
  ⟨5585199,5776131⟩,
  ⟨5582136,5773137⟩,
  ⟨5579098,5770168⟩,
  ⟨5576085,5767224⟩,
  ⟨5573096,5764304⟩,
  ⟨5570131,5761408⟩,
  ⟨5567190,5758535⟩,
  ⟨5564272,5755685⟩,
  ⟨5561376,5752857⟩,
  ⟨5558504,5750051⟩,
  ⟨5555653,5747268⟩,
  ⟨5552824,5744506⟩,
  ⟨5550016,5741764⟩,
  ⟨5547229,5739044⟩,
  ⟨5544463,5736344⟩,
  ⟨5541718,5733665⟩
]

theorem screenB541500Block00096_00128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00096 screenB541500Boundary00128 screenB541500Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 96 screenB541500Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00128_00160 : List CellEndpoint := [
  ⟨5538992,5731005⟩,
  ⟨5536286,5728365⟩,
  ⟨5533600,5725743⟩,
  ⟨5530933,5723141⟩,
  ⟨5528285,5720558⟩,
  ⟨5525656,5717993⟩,
  ⟨5523045,5715446⟩,
  ⟨5520452,5712917⟩,
  ⟨5517877,5710406⟩,
  ⟨5515319,5707912⟩,
  ⟨5512779,5705435⟩,
  ⟨5510256,5702975⟩,
  ⟨5507750,5700532⟩,
  ⟨5505261,5698105⟩,
  ⟨5502788,5695694⟩,
  ⟨5500331,5693299⟩,
  ⟨5497890,5690920⟩,
  ⟨5495465,5688556⟩,
  ⟨5493056,5686208⟩,
  ⟨5490661,5683875⟩,
  ⟨5488282,5681557⟩,
  ⟨5485918,5679253⟩,
  ⟨5483569,5676965⟩,
  ⟨5481234,5674690⟩,
  ⟨5478914,5672430⟩,
  ⟨5476608,5670183⟩,
  ⟨5474316,5667951⟩,
  ⟨5472037,5665732⟩,
  ⟨5469773,5663526⟩,
  ⟨5467522,5661334⟩,
  ⟨5465284,5659155⟩,
  ⟨5463059,5656988⟩
]

theorem screenB541500Block00128_00160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00128 screenB541500Boundary00160 screenB541500Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 128 screenB541500Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00160_00192 : List CellEndpoint := [
  ⟨5460848,5654835⟩,
  ⟨5458649,5652694⟩,
  ⟨5456463,5650566⟩,
  ⟨5454289,5648450⟩,
  ⟨5452128,5646347⟩,
  ⟨5449979,5644255⟩,
  ⟨5447843,5642175⟩,
  ⟨5445718,5640107⟩,
  ⟨5443605,5638051⟩,
  ⟨5441504,5636006⟩,
  ⟨5439414,5633973⟩,
  ⟨5437336,5631951⟩,
  ⟨5435269,5629939⟩,
  ⟨5433213,5627939⟩,
  ⟨5431169,5625950⟩,
  ⟨5429135,5623972⟩,
  ⟨5427112,5622004⟩,
  ⟨5425100,5620046⟩,
  ⟨5423098,5618099⟩,
  ⟨5421107,5616163⟩,
  ⟨5419126,5614236⟩,
  ⟨5417156,5612320⟩,
  ⟨5415195,5610413⟩,
  ⟨5413245,5608516⟩,
  ⟨5411304,5606629⟩,
  ⟨5409373,5604752⟩,
  ⟨5407452,5602884⟩,
  ⟨5405541,5601026⟩,
  ⟨5403639,5599177⟩,
  ⟨5401747,5597337⟩,
  ⟨5399863,5595506⟩,
  ⟨5397990,5593685⟩
]

theorem screenB541500Block00160_00192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00160 screenB541500Boundary00192 screenB541500Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 160 screenB541500Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00192_00224 : List CellEndpoint := [
  ⟨5396125,5591872⟩,
  ⟨5394269,5590068⟩,
  ⟨5392422,5588273⟩,
  ⟨5390584,5586487⟩,
  ⟨5388755,5584709⟩,
  ⟨5386934,5582940⟩,
  ⟨5385122,5581179⟩,
  ⟨5383319,5579427⟩,
  ⟨5381524,5577683⟩,
  ⟨5379737,5575947⟩,
  ⟨5377959,5574219⟩,
  ⟨5376189,5572499⟩,
  ⟨5374427,5570787⟩,
  ⟨5372673,5569083⟩,
  ⟨5370927,5567387⟩,
  ⟨5369188,5565698⟩,
  ⟨5367458,5564018⟩,
  ⟨5365735,5562344⟩,
  ⟨5364020,5560679⟩,
  ⟨5362313,5559020⟩,
  ⟨5360613,5557370⟩,
  ⟨5358921,5555726⟩,
  ⟨5357236,5554090⟩,
  ⟨5355558,5552460⟩,
  ⟨5353888,5550838⟩,
  ⟨5352224,5549223⟩,
  ⟨5350568,5547615⟩,
  ⟨5348919,5546014⟩,
  ⟨5347277,5544420⟩,
  ⟨5345642,5542833⟩,
  ⟨5344014,5541252⟩,
  ⟨5342393,5539678⟩
]

theorem screenB541500Block00192_00224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00192 screenB541500Boundary00224 screenB541500Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 192 screenB541500Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00224_00256 : List CellEndpoint := [
  ⟨5340778,5538111⟩,
  ⟨5339170,5536550⟩,
  ⟨5337569,5534995⟩,
  ⟨5335974,5533448⟩,
  ⟨5334386,5531906⟩,
  ⟨5332804,5530371⟩,
  ⟨5331229,5528842⟩,
  ⟨5329660,5527320⟩,
  ⟨5328098,5525803⟩,
  ⟨5326541,5524293⟩,
  ⟨5324991,5522789⟩,
  ⟨5323447,5521291⟩,
  ⟨5321910,5519798⟩,
  ⟨5320378,5518312⟩,
  ⟨5318852,5516832⟩,
  ⟨5317332,5515357⟩,
  ⟨5315818,5513888⟩,
  ⟨5314310,5512425⟩,
  ⟨5312808,5510968⟩,
  ⟨5311312,5509516⟩,
  ⟨5309821,5508070⟩,
  ⟨5308336,5506630⟩,
  ⟨5306857,5505195⟩,
  ⟨5305383,5503765⟩,
  ⟨5303915,5502341⟩,
  ⟨5302452,5500923⟩,
  ⟨5300995,5499509⟩,
  ⟨5299543,5498101⟩,
  ⟨5298097,5496698⟩,
  ⟨5296655,5495301⟩,
  ⟨5295220,5493908⟩,
  ⟨5293789,5492521⟩
]

theorem screenB541500Block00224_00256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00224 screenB541500Boundary00256 screenB541500Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 224 screenB541500Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00256_00288 : List CellEndpoint := [
  ⟨5292364,5491139⟩,
  ⟨5290944,5489762⟩,
  ⟨5289529,5488390⟩,
  ⟨5288119,5487023⟩,
  ⟨5286714,5485661⟩,
  ⟨5285314,5484303⟩,
  ⟨5283919,5482951⟩,
  ⟨5282529,5481604⟩,
  ⟨5281144,5480261⟩,
  ⟨5279764,5478923⟩,
  ⟨5278389,5477590⟩,
  ⟨5277018,5476261⟩,
  ⟨5275653,5474937⟩,
  ⟨5274292,5473618⟩,
  ⟨5272935,5472304⟩,
  ⟨5271584,5470993⟩,
  ⟨5270237,5469688⟩,
  ⟨5268894,5468387⟩,
  ⟨5267557,5467090⟩,
  ⟨5266223,5465798⟩,
  ⟨5264895,5464511⟩,
  ⟨5263570,5463227⟩,
  ⟨5262251,5461948⟩,
  ⟨5260935,5460674⟩,
  ⟨5259624,5459403⟩,
  ⟨5258318,5458137⟩,
  ⟨5257015,5456875⟩,
  ⟨5255717,5455617⟩,
  ⟨5254423,5454364⟩,
  ⟨5253134,5453114⟩,
  ⟨5251848,5451869⟩,
  ⟨5250567,5450628⟩
]

theorem screenB541500Block00256_00288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00256 screenB541500Boundary00288 screenB541500Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 256 screenB541500Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00288_00320 : List CellEndpoint := [
  ⟨5249290,5449391⟩,
  ⟨5248017,5448157⟩,
  ⟨5246749,5446928⟩,
  ⟨5245484,5445703⟩,
  ⟨5244223,5444482⟩,
  ⟨5242966,5443264⟩,
  ⟨5241714,5442051⟩,
  ⟨5240465,5440841⟩,
  ⟨5239220,5439636⟩,
  ⟨5237979,5438434⟩,
  ⟨5236742,5437236⟩,
  ⟨5235509,5436041⟩,
  ⟨5234280,5434851⟩,
  ⟨5233054,5433664⟩,
  ⟨5231833,5432480⟩,
  ⟨5230615,5431301⟩,
  ⟨5229400,5430125⟩,
  ⟨5228190,5428953⟩,
  ⟨5226983,5427784⟩,
  ⟨5225780,5426619⟩,
  ⟨5224580,5425457⟩,
  ⟨5223384,5424299⟩,
  ⟨5222192,5423145⟩,
  ⟨5221003,5421994⟩,
  ⟨5219818,5420846⟩,
  ⟨5218636,5419702⟩,
  ⟨5217458,5418562⟩,
  ⟨5216284,5417424⟩,
  ⟨5215112,5416290⟩,
  ⟨5213945,5415160⟩,
  ⟨5212780,5414033⟩,
  ⟨5211619,5412909⟩
]

theorem screenB541500Block00288_00320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00288 screenB541500Boundary00320 screenB541500Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 288 screenB541500Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00320_00352 : List CellEndpoint := [
  ⟨5210462,5411788⟩,
  ⟨5209308,5410671⟩,
  ⟨5208157,5409557⟩,
  ⟨5207009,5408446⟩,
  ⟨5205865,5407339⟩,
  ⟨5204724,5406234⟩,
  ⟨5203586,5405133⟩,
  ⟨5202452,5404035⟩,
  ⟨5201321,5402940⟩,
  ⟨5200193,5401848⟩,
  ⟨5199068,5400760⟩,
  ⟨5197946,5399674⟩,
  ⟨5196828,5398592⟩,
  ⟨5195712,5397512⟩,
  ⟨5194600,5396436⟩,
  ⟨5193491,5395362⟩,
  ⟨5192385,5394292⟩,
  ⟨5191281,5393225⟩,
  ⟨5190181,5392160⟩,
  ⟨5189084,5391099⟩,
  ⟨5187990,5390040⟩,
  ⟨5186899,5388984⟩,
  ⟨5185811,5387932⟩,
  ⟨5184726,5386882⟩,
  ⟨5183644,5385835⟩,
  ⟨5182565,5384791⟩,
  ⟨5181489,5383749⟩,
  ⟨5180415,5382711⟩,
  ⟨5179345,5381675⟩,
  ⟨5178277,5380642⟩,
  ⟨5177212,5379612⟩,
  ⟨5176150,5378585⟩
]

theorem screenB541500Block00320_00352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00320 screenB541500Boundary00352 screenB541500Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 320 screenB541500Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00352_00384 : List CellEndpoint := [
  ⟨5175091,5377560⟩,
  ⟨5174034,5376538⟩,
  ⟨5172981,5375519⟩,
  ⟨5171930,5374502⟩,
  ⟨5170882,5373488⟩,
  ⟨5169836,5372477⟩,
  ⟨5168794,5371469⟩,
  ⟨5167754,5370463⟩,
  ⟨5166716,5369459⟩,
  ⟨5165682,5368459⟩,
  ⟨5164650,5367461⟩,
  ⟨5163621,5366465⟩,
  ⟨5162594,5365472⟩,
  ⟨5161570,5364482⟩,
  ⟨5160548,5363494⟩,
  ⟨5159530,5362509⟩,
  ⟨5158513,5361526⟩,
  ⟨5157500,5360546⟩,
  ⟨5156488,5359568⟩,
  ⟨5155480,5358592⟩,
  ⟨5154474,5357619⟩,
  ⟨5153470,5356649⟩,
  ⟨5152469,5355681⟩,
  ⟨5151470,5354715⟩,
  ⟨5150474,5353752⟩,
  ⟨5149481,5352791⟩,
  ⟨5148489,5351833⟩,
  ⟨5147500,5350877⟩,
  ⟨5146514,5349923⟩,
  ⟨5145530,5348972⟩,
  ⟨5144549,5348023⟩,
  ⟨5143569,5347076⟩
]

theorem screenB541500Block00352_00384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00352 screenB541500Boundary00384 screenB541500Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 352 screenB541500Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00384_00416 : List CellEndpoint := [
  ⟨5142593,5346132⟩,
  ⟨5141618,5345190⟩,
  ⟨5140646,5344250⟩,
  ⟨5139676,5343313⟩,
  ⟨5138709,5342377⟩,
  ⟨5137744,5341444⟩,
  ⟨5136781,5340514⟩,
  ⟨5135820,5339585⟩,
  ⟨5134862,5338659⟩,
  ⟨5133906,5337735⟩,
  ⟨5132952,5336813⟩,
  ⟨5132001,5335893⟩,
  ⟨5131052,5334976⟩,
  ⟨5130105,5334060⟩,
  ⟨5129160,5333147⟩,
  ⟨5128217,5332236⟩,
  ⟨5127277,5331327⟩,
  ⟨5126338,5330420⟩,
  ⟨5125402,5329516⟩,
  ⟨5124469,5328613⟩,
  ⟨5123537,5327713⟩,
  ⟨5122607,5326814⟩,
  ⟨5121680,5325918⟩,
  ⟨5120754,5325024⟩,
  ⟨5119831,5324132⟩,
  ⟨5118910,5323241⟩,
  ⟨5117991,5322353⟩,
  ⟨5117074,5321467⟩,
  ⟨5116159,5320583⟩,
  ⟨5115246,5319701⟩,
  ⟨5114335,5318821⟩,
  ⟨5113427,5317943⟩
]

theorem screenB541500Block00384_00416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00384 screenB541500Boundary00416 screenB541500Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 384 screenB541500Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00416_00448 : List CellEndpoint := [
  ⟨5112520,5317067⟩,
  ⟨5111615,5316193⟩,
  ⟨5110712,5315320⟩,
  ⟨5109812,5314450⟩,
  ⟨5108913,5313582⟩,
  ⟨5108016,5312716⟩,
  ⟨5107122,5311851⟩,
  ⟨5106229,5310989⟩,
  ⟨5105338,5310128⟩,
  ⟨5104449,5309269⟩,
  ⟨5103562,5308412⟩,
  ⟨5102677,5307558⟩,
  ⟨5101794,5306704⟩,
  ⟨5100913,5305853⟩,
  ⟨5100034,5305004⟩,
  ⟨5099156,5304156⟩,
  ⟨5098281,5303311⟩,
  ⟨5097407,5302467⟩,
  ⟨5096536,5301625⟩,
  ⟨5095666,5300785⟩,
  ⟨5094798,5299946⟩,
  ⟨5093932,5299110⟩,
  ⟨5093067,5298275⟩,
  ⟨5092205,5297442⟩,
  ⟨5091344,5296610⟩,
  ⟨5090485,5295781⟩,
  ⟨5089628,5294953⟩,
  ⟨5088773,5294127⟩,
  ⟨5087919,5293303⟩,
  ⟨5087068,5292480⟩,
  ⟨5086218,5291660⟩,
  ⟨5085370,5290840⟩
]

theorem screenB541500Block00416_00448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00416 screenB541500Boundary00448 screenB541500Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 416 screenB541500Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00448_00480 : List CellEndpoint := [
  ⟨5084523,5290023⟩,
  ⟨5083679,5289207⟩,
  ⟨5082836,5288393⟩,
  ⟨5081995,5287581⟩,
  ⟨5081155,5286771⟩,
  ⟨5080318,5285962⟩,
  ⟨5079482,5285154⟩,
  ⟨5078647,5284349⟩,
  ⟨5077815,5283545⟩,
  ⟨5076984,5282743⟩,
  ⟨5076155,5281942⟩,
  ⟨5075327,5281143⟩,
  ⟨5074501,5280345⟩,
  ⟨5073677,5279550⟩,
  ⟨5072855,5278756⟩,
  ⟨5072034,5277963⟩,
  ⟨5071215,5277172⟩,
  ⟨5070397,5276383⟩,
  ⟨5069581,5275595⟩,
  ⟨5068767,5274809⟩,
  ⟨5067954,5274024⟩,
  ⟨5067143,5273241⟩,
  ⟨5066333,5272459⟩,
  ⟨5065525,5271680⟩,
  ⟨5064719,5270901⟩,
  ⟨5063914,5270124⟩,
  ⟨5063111,5269349⟩,
  ⟨5062310,5268575⟩,
  ⟨5061510,5267803⟩,
  ⟨5060711,5267032⟩,
  ⟨5059914,5266263⟩,
  ⟨5059119,5265495⟩
]

theorem screenB541500Block00448_00480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00448 screenB541500Boundary00480 screenB541500Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 448 screenB541500Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00480_00512 : List CellEndpoint := [
  ⟨5058325,5264729⟩,
  ⟨5057533,5263964⟩,
  ⟨5056742,5263201⟩,
  ⟨5055953,5262439⟩,
  ⟨5055165,5261679⟩,
  ⟨5054379,5260920⟩,
  ⟨5053594,5260162⟩,
  ⟨5052811,5259406⟩,
  ⟨5052029,5258652⟩,
  ⟨5051249,5257899⟩,
  ⟨5050470,5257147⟩,
  ⟨5049693,5256397⟩,
  ⟨5048917,5255648⟩,
  ⟨5048142,5254901⟩,
  ⟨5047369,5254155⟩,
  ⟨5046598,5253410⟩,
  ⟨5045828,5252667⟩,
  ⟨5045059,5251926⟩,
  ⟨5044292,5251185⟩,
  ⟨5043526,5250446⟩,
  ⟨5042762,5249709⟩,
  ⟨5041999,5248972⟩,
  ⟨5041238,5248238⟩,
  ⟨5040478,5247504⟩,
  ⟨5039719,5246772⟩,
  ⟨5038962,5246041⟩,
  ⟨5038206,5245312⟩,
  ⟨5037451,5244584⟩,
  ⟨5036698,5243857⟩,
  ⟨5035946,5243132⟩,
  ⟨5035196,5242408⟩,
  ⟨5034447,5241685⟩
]

theorem screenB541500Block00480_00512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00480 screenB541500Boundary00512 screenB541500Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 480 screenB541500Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00512_00544 : List CellEndpoint := [
  ⟨5033699,5240964⟩,
  ⟨5032953,5240244⟩,
  ⟨5032208,5239525⟩,
  ⟨5031464,5238808⟩,
  ⟨5030722,5238091⟩,
  ⟨5029981,5237377⟩,
  ⟨5029242,5236663⟩,
  ⟨5028503,5235951⟩,
  ⟨5027766,5235240⟩,
  ⟨5027031,5234530⟩,
  ⟨5026296,5233822⟩,
  ⟨5025563,5233114⟩,
  ⟨5024831,5232408⟩,
  ⟨5024101,5231704⟩,
  ⟨5023372,5231000⟩,
  ⟨5022644,5230298⟩,
  ⟨5021917,5229597⟩,
  ⟨5021192,5228898⟩,
  ⟨5020468,5228199⟩,
  ⟨5019745,5227502⟩,
  ⟨5019023,5226806⟩,
  ⟨5018303,5226111⟩,
  ⟨5017584,5225417⟩,
  ⟨5016866,5224725⟩,
  ⟨5016150,5224034⟩,
  ⟨5015434,5223344⟩,
  ⟨5014720,5222655⟩,
  ⟨5014007,5221968⟩,
  ⟨5013296,5221281⟩,
  ⟨5012585,5220596⟩,
  ⟨5011876,5219912⟩,
  ⟨5011168,5219229⟩
]

theorem screenB541500Block00512_00544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00512 screenB541500Boundary00544 screenB541500Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 512 screenB541500Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00544_00576 : List CellEndpoint := [
  ⟨5010461,5218548⟩,
  ⟨5009756,5217867⟩,
  ⟨5009052,5217188⟩,
  ⟨5008348,5216510⟩,
  ⟨5007646,5215833⟩,
  ⟨5006946,5215157⟩,
  ⟨5006246,5214482⟩,
  ⟨5005547,5213809⟩,
  ⟨5004850,5213136⟩,
  ⟨5004154,5212465⟩,
  ⟨5003459,5211795⟩,
  ⟨5002765,5211126⟩,
  ⟨5002073,5210458⟩,
  ⟨5001381,5209791⟩,
  ⟨5000691,5209126⟩,
  ⟨5000002,5208461⟩,
  ⟨4999314,5207798⟩,
  ⟨4998627,5207135⟩,
  ⟨4997941,5206474⟩,
  ⟨4997256,5205814⟩,
  ⟨4996573,5205155⟩,
  ⟨4995891,5204497⟩,
  ⟨4995209,5203840⟩,
  ⟨4994529,5203184⟩,
  ⟨4993850,5202530⟩,
  ⟨4993172,5201876⟩,
  ⟨4992495,5201223⟩,
  ⟨4991820,5200572⟩,
  ⟨4991145,5199921⟩,
  ⟨4990471,5199272⟩,
  ⟨4989799,5198624⟩,
  ⟨4989128,5197977⟩
]

theorem screenB541500Block00544_00576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00544 screenB541500Boundary00576 screenB541500Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 544 screenB541500Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00576_00608 : List CellEndpoint := [
  ⟨4988457,5197330⟩,
  ⟨4987788,5196685⟩,
  ⟨4987120,5196041⟩,
  ⟨4986453,5195398⟩,
  ⟨4985787,5194756⟩,
  ⟨4985122,5194115⟩,
  ⟨4984458,5193475⟩,
  ⟨4983795,5192836⟩,
  ⟨4983133,5192198⟩,
  ⟨4982473,5191561⟩,
  ⟨4981813,5190925⟩,
  ⟨4981154,5190290⟩,
  ⟨4980497,5189656⟩,
  ⟨4979840,5189024⟩,
  ⟨4979185,5188392⟩,
  ⟨4978530,5187761⟩,
  ⟨4977877,5187131⟩,
  ⟨4977224,5186502⟩,
  ⟨4976573,5185874⟩,
  ⟨4975922,5185247⟩,
  ⟨4975273,5184621⟩,
  ⟨4974625,5183996⟩,
  ⟨4973977,5183372⟩,
  ⟨4973331,5182749⟩,
  ⟨4972685,5182127⟩,
  ⟨4972041,5181506⟩,
  ⟨4971397,5180886⟩,
  ⟨4970755,5180267⟩,
  ⟨4970114,5179649⟩,
  ⟨4969473,5179031⟩,
  ⟨4968834,5178415⟩,
  ⟨4968195,5177800⟩
]

theorem screenB541500Block00576_00608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00576 screenB541500Boundary00608 screenB541500Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 576 screenB541500Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00608_00640 : List CellEndpoint := [
  ⟨4967558,5177185⟩,
  ⟨4966921,5176572⟩,
  ⟨4966285,5175959⟩,
  ⟨4965651,5175348⟩,
  ⟨4965017,5174737⟩,
  ⟨4964384,5174127⟩,
  ⟨4963753,5173519⟩,
  ⟨4963122,5172911⟩,
  ⟨4962492,5172304⟩,
  ⟨4961863,5171698⟩,
  ⟨4961235,5171093⟩,
  ⟨4960608,5170488⟩,
  ⟨4959982,5169885⟩,
  ⟨4959357,5169283⟩,
  ⟨4958733,5168681⟩,
  ⟨4958109,5168081⟩,
  ⟨4957487,5167481⟩,
  ⟨4956865,5166882⟩,
  ⟨4956245,5166284⟩,
  ⟨4955625,5165687⟩,
  ⟨4955007,5165091⟩,
  ⟨4954389,5164496⟩,
  ⟨4953772,5163902⟩,
  ⟨4953156,5163308⟩,
  ⟨4952541,5162715⟩,
  ⟨4951927,5162124⟩,
  ⟨4951313,5161533⟩,
  ⟨4950701,5160943⟩,
  ⟨4950090,5160354⟩,
  ⟨4949479,5159766⟩,
  ⟨4948869,5159178⟩,
  ⟨4948260,5158592⟩
]

theorem screenB541500Block00608_00640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00608 screenB541500Boundary00640 screenB541500Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 608 screenB541500Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00640_00672 : List CellEndpoint := [
  ⟨4947652,5158006⟩,
  ⟨4947045,5157421⟩,
  ⟨4946439,5156837⟩,
  ⟨4945834,5156254⟩,
  ⟨4945229,5155672⟩,
  ⟨4944626,5155090⟩,
  ⟨4944023,5154510⟩,
  ⟨4943421,5153930⟩,
  ⟨4942820,5153351⟩,
  ⟨4942220,5152773⟩,
  ⟨4941621,5152195⟩,
  ⟨4941022,5151619⟩,
  ⟨4940425,5151043⟩,
  ⟨4939828,5150469⟩,
  ⟨4939232,5149895⟩,
  ⟨4938637,5149321⟩,
  ⟨4938043,5148749⟩,
  ⟨4937449,5148177⟩,
  ⟨4936857,5147607⟩,
  ⟨4936265,5147037⟩,
  ⟨4935674,5146468⟩,
  ⟨4935084,5145899⟩,
  ⟨4934495,5145332⟩,
  ⟨4933907,5144765⟩,
  ⟨4933319,5144199⟩,
  ⟨4932732,5143634⟩,
  ⟨4932146,5143070⟩,
  ⟨4931561,5142506⟩,
  ⟨4930977,5141943⟩,
  ⟨4930393,5141381⟩,
  ⟨4929811,5140820⟩,
  ⟨4929229,5140260⟩
]

theorem screenB541500Block00640_00672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00640 screenB541500Boundary00672 screenB541500Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 640 screenB541500Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00672_00704 : List CellEndpoint := [
  ⟨4928648,5139700⟩,
  ⟨4928067,5139141⟩,
  ⟨4927488,5138583⟩,
  ⟨4926909,5138026⟩,
  ⟨4926331,5137469⟩,
  ⟨4925754,5136914⟩,
  ⟨4925178,5136359⟩,
  ⟨4924602,5135804⟩,
  ⟨4924027,5135251⟩,
  ⟨4923453,5134698⟩,
  ⟨4922880,5134146⟩,
  ⟨4922308,5133595⟩,
  ⟨4921736,5133044⟩,
  ⟨4921165,5132495⟩,
  ⟨4920595,5131946⟩,
  ⟨4920026,5131397⟩,
  ⟨4919457,5130850⟩,
  ⟨4918889,5130303⟩,
  ⟨4918322,5129757⟩,
  ⟨4917756,5129212⟩,
  ⟨4917190,5128667⟩,
  ⟨4916626,5128123⟩,
  ⟨4916062,5127580⟩,
  ⟨4915498,5127038⟩,
  ⟨4914936,5126496⟩,
  ⟨4914374,5125956⟩,
  ⟨4913813,5125415⟩,
  ⟨4913253,5124876⟩,
  ⟨4912693,5124337⟩,
  ⟨4912134,5123799⟩,
  ⟨4911576,5123262⟩,
  ⟨4911019,5122725⟩
]

theorem screenB541500Block00672_00704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00672 screenB541500Boundary00704 screenB541500Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 672 screenB541500Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00704_00736 : List CellEndpoint := [
  ⟨4910462,5122189⟩,
  ⟨4909906,5121654⟩,
  ⟨4909351,5121120⟩,
  ⟨4908797,5120586⟩,
  ⟨4908243,5120053⟩,
  ⟨4907690,5119520⟩,
  ⟨4907138,5118989⟩,
  ⟨4906586,5118458⟩,
  ⟨4906035,5117927⟩,
  ⟨4905485,5117398⟩,
  ⟨4904936,5116869⟩,
  ⟨4904387,5116341⟩,
  ⟨4903839,5115813⟩,
  ⟨4903292,5115286⟩,
  ⟨4902745,5114760⟩,
  ⟨4902199,5114235⟩,
  ⟨4901654,5113710⟩,
  ⟨4901110,5113186⟩,
  ⟨4900566,5112662⟩,
  ⟨4900023,5112140⟩,
  ⟨4899480,5111618⟩,
  ⟨4898939,5111096⟩,
  ⟨4898398,5110575⟩,
  ⟨4897857,5110055⟩,
  ⟨4897318,5109536⟩,
  ⟨4896779,5109017⟩,
  ⟨4896241,5108499⟩,
  ⟨4895703,5107982⟩,
  ⟨4895166,5107465⟩,
  ⟨4894630,5106949⟩,
  ⟨4894094,5106433⟩,
  ⟨4893559,5105919⟩
]

theorem screenB541500Block00704_00736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00704 screenB541500Boundary00736 screenB541500Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 704 screenB541500Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00736_00768 : List CellEndpoint := [
  ⟨4893025,5105404⟩,
  ⟨4892492,5104891⟩,
  ⟨4891959,5104378⟩,
  ⟨4891427,5103866⟩,
  ⟨4890895,5103354⟩,
  ⟨4890364,5102843⟩,
  ⟨4889834,5102333⟩,
  ⟨4889304,5101823⟩,
  ⟨4888776,5101314⟩,
  ⟨4888247,5100806⟩,
  ⟨4887720,5100298⟩,
  ⟨4887193,5099791⟩,
  ⟨4886667,5099285⟩,
  ⟨4886141,5098779⟩,
  ⟨4885616,5098274⟩,
  ⟨4885092,5097769⟩,
  ⟨4884568,5097265⟩,
  ⟨4884045,5096762⟩,
  ⟨4883522,5096259⟩,
  ⟨4883001,5095757⟩,
  ⟨4882480,5095256⟩,
  ⟨4881959,5094755⟩,
  ⟨4881439,5094254⟩,
  ⟨4880920,5093755⟩,
  ⟨4880401,5093256⟩,
  ⟨4879883,5092757⟩,
  ⟨4879366,5092260⟩,
  ⟨4878849,5091762⟩,
  ⟨4878333,5091266⟩,
  ⟨4877818,5090770⟩,
  ⟨4877303,5090274⟩,
  ⟨4876789,5089780⟩
]

theorem screenB541500Block00736_00768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00736 screenB541500Boundary00768 screenB541500Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 736 screenB541500Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00768_00800 : List CellEndpoint := [
  ⟨4876275,5089286⟩,
  ⟨4875762,5088792⟩,
  ⟨4875250,5088299⟩,
  ⟨4874738,5087807⟩,
  ⟨4874227,5087315⟩,
  ⟨4873717,5086824⟩,
  ⟨4873207,5086333⟩,
  ⟨4872697,5085843⟩,
  ⟨4872189,5085354⟩,
  ⟨4871680,5084865⟩,
  ⟨4871173,5084376⟩,
  ⟨4870666,5083889⟩,
  ⟨4870160,5083402⟩,
  ⟨4869654,5082915⟩,
  ⟨4869149,5082429⟩,
  ⟨4868645,5081944⟩,
  ⟨4868141,5081459⟩,
  ⟨4867637,5080975⟩,
  ⟨4867135,5080491⟩,
  ⟨4866632,5080008⟩,
  ⟨4866131,5079526⟩,
  ⟨4865630,5079044⟩,
  ⟨4865130,5078562⟩,
  ⟨4864630,5078082⟩,
  ⟨4864131,5077601⟩,
  ⟨4863632,5077122⟩,
  ⟨4863134,5076643⟩,
  ⟨4862637,5076164⟩,
  ⟨4862140,5075686⟩,
  ⟨4861643,5075209⟩,
  ⟨4861148,5074732⟩,
  ⟨4860652,5074256⟩
]

theorem screenB541500Block00768_00800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00768 screenB541500Boundary00800 screenB541500Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 768 screenB541500Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00800_00832 : List CellEndpoint := [
  ⟨4860158,5073780⟩,
  ⟨4859664,5073305⟩,
  ⟨4859170,5072830⟩,
  ⟨4858678,5072356⟩,
  ⟨4858185,5071882⟩,
  ⟨4857693,5071409⟩,
  ⟨4857202,5070937⟩,
  ⟨4856712,5070465⟩,
  ⟨4856222,5069994⟩,
  ⟨4855732,5069523⟩,
  ⟨4855243,5069052⟩,
  ⟨4854755,5068583⟩,
  ⟨4854267,5068114⟩,
  ⟨4853780,5067645⟩,
  ⟨4853293,5067177⟩,
  ⟨4852807,5066709⟩,
  ⟨4852321,5066242⟩,
  ⟨4851836,5065776⟩,
  ⟨4851352,5065309⟩,
  ⟨4850868,5064844⟩,
  ⟨4850384,5064379⟩,
  ⟨4849901,5063915⟩,
  ⟨4849419,5063451⟩,
  ⟨4848937,5062987⟩,
  ⟨4848456,5062525⟩,
  ⟨4847975,5062062⟩,
  ⟨4847495,5061600⟩,
  ⟨4847015,5061139⟩,
  ⟨4846536,5060678⟩,
  ⟨4846058,5060218⟩,
  ⟨4845580,5059758⟩,
  ⟨4845102,5059299⟩
]

theorem screenB541500Block00800_00832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00800 screenB541500Boundary00832 screenB541500Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 800 screenB541500Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00832_00864 : List CellEndpoint := [
  ⟨4844625,5058840⟩,
  ⟨4844149,5058382⟩,
  ⟨4843673,5057925⟩,
  ⟨4843197,5057467⟩,
  ⟨4842722,5057011⟩,
  ⟨4842248,5056555⟩,
  ⟨4841774,5056099⟩,
  ⟨4841301,5055644⟩,
  ⟨4840828,5055189⟩,
  ⟨4840356,5054735⟩,
  ⟨4839884,5054281⟩,
  ⟨4839413,5053828⟩,
  ⟨4838942,5053376⟩,
  ⟨4838472,5052923⟩,
  ⟨4838002,5052472⟩,
  ⟨4837533,5052021⟩,
  ⟨4837064,5051570⟩,
  ⟨4836596,5051120⟩,
  ⟨4836128,5050670⟩,
  ⟨4835661,5050221⟩,
  ⟨4835195,5049772⟩,
  ⟨4834728,5049324⟩,
  ⟨4834263,5048876⟩,
  ⟨4833798,5048429⟩,
  ⟨4833333,5047983⟩,
  ⟨4832869,5047536⟩,
  ⟨4832405,5047091⟩,
  ⟨4831942,5046645⟩,
  ⟨4831480,5046200⟩,
  ⟨4831017,5045756⟩,
  ⟨4830556,5045312⟩,
  ⟨4830095,5044869⟩
]

theorem screenB541500Block00832_00864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00832 screenB541500Boundary00864 screenB541500Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 832 screenB541500Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00864_00896 : List CellEndpoint := [
  ⟨4829634,5044426⟩,
  ⟨4829174,5043984⟩,
  ⟨4828714,5043542⟩,
  ⟨4828255,5043100⟩,
  ⟨4827796,5042659⟩,
  ⟨4827338,5042219⟩,
  ⟨4826880,5041779⟩,
  ⟨4826423,5041339⟩,
  ⟨4825966,5040900⟩,
  ⟨4825510,5040461⟩,
  ⟨4825054,5040023⟩,
  ⟨4824599,5039585⟩,
  ⟨4824144,5039148⟩,
  ⟨4823690,5038711⟩,
  ⟨4823236,5038275⟩,
  ⟨4822782,5037839⟩,
  ⟨4822329,5037404⟩,
  ⟨4821877,5036969⟩,
  ⟨4821425,5036534⟩,
  ⟨4820974,5036100⟩,
  ⟨4820523,5035667⟩,
  ⟨4820072,5035234⟩,
  ⟨4819622,5034801⟩,
  ⟨4819172,5034369⟩,
  ⟨4818723,5033937⟩,
  ⟨4818274,5033506⟩,
  ⟨4817826,5033075⟩,
  ⟨4817378,5032645⟩,
  ⟨4816931,5032215⟩,
  ⟨4816484,5031785⟩,
  ⟨4816038,5031356⟩,
  ⟨4815592,5030928⟩
]

theorem screenB541500Block00864_00896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00864 screenB541500Boundary00896 screenB541500Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 864 screenB541500Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00896_00928 : List CellEndpoint := [
  ⟨4815146,5030499⟩,
  ⟨4814701,5030072⟩,
  ⟨4814257,5029644⟩,
  ⟨4813813,5029218⟩,
  ⟨4813369,5028791⟩,
  ⟨4812926,5028365⟩,
  ⟨4812483,5027940⟩,
  ⟨4812041,5027515⟩,
  ⟨4811599,5027090⟩,
  ⟨4811158,5026666⟩,
  ⟨4810717,5026242⟩,
  ⟨4810276,5025819⟩,
  ⟨4809836,5025396⟩,
  ⟨4809397,5024973⟩,
  ⟨4808958,5024551⟩,
  ⟨4808519,5024130⟩,
  ⟨4808081,5023708⟩,
  ⟨4807643,5023288⟩,
  ⟨4807206,5022867⟩,
  ⟨4806769,5022448⟩,
  ⟨4806332,5022028⟩,
  ⟨4805896,5021609⟩,
  ⟨4805461,5021190⟩,
  ⟨4805025,5020772⟩,
  ⟨4804591,5020354⟩,
  ⟨4804156,5019937⟩,
  ⟨4803723,5019520⟩,
  ⟨4803289,5019104⟩,
  ⟨4802856,5018688⟩,
  ⟨4802424,5018272⟩,
  ⟨4801991,5017857⟩,
  ⟨4801560,5017442⟩
]

theorem screenB541500Block00896_00928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00896 screenB541500Boundary00928 screenB541500Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 896 screenB541500Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00928_00960 : List CellEndpoint := [
  ⟨4801128,5017027⟩,
  ⟨4800698,5016613⟩,
  ⟨4800267,5016200⟩,
  ⟨4799837,5015787⟩,
  ⟨4799408,5015374⟩,
  ⟨4798979,5014961⟩,
  ⟨4798550,5014549⟩,
  ⟨4798122,5014138⟩,
  ⟨4797694,5013727⟩,
  ⟨4797266,5013316⟩,
  ⟨4796839,5012906⟩,
  ⟨4796413,5012496⟩,
  ⟨4795986,5012086⟩,
  ⟨4795561,5011677⟩,
  ⟨4795135,5011268⟩,
  ⟨4794710,5010860⟩,
  ⟨4794286,5010452⟩,
  ⟨4793862,5010045⟩,
  ⟨4793438,5009638⟩,
  ⟨4793015,5009231⟩,
  ⟨4792592,5008825⟩,
  ⟨4792169,5008419⟩,
  ⟨4791747,5008013⟩,
  ⟨4791326,5007608⟩,
  ⟨4790904,5007203⟩,
  ⟨4790484,5006799⟩,
  ⟨4790063,5006395⟩,
  ⟨4789643,5005992⟩,
  ⟨4789224,5005589⟩,
  ⟨4788804,5005186⟩,
  ⟨4788386,5004783⟩,
  ⟨4787967,5004381⟩
]

theorem screenB541500Block00928_00960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00928 screenB541500Boundary00960 screenB541500Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 928 screenB541500Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00960_00992 : List CellEndpoint := [
  ⟨4787549,5003980⟩,
  ⟨4787132,5003579⟩,
  ⟨4786714,5003178⟩,
  ⟨4786298,5002777⟩,
  ⟨4785881,5002377⟩,
  ⟨4785465,5001978⟩,
  ⟨4785049,5001579⟩,
  ⟨4784634,5001180⟩,
  ⟨4784219,5000781⟩,
  ⟨4783805,5000383⟩,
  ⟨4783391,4999985⟩,
  ⟨4782977,4999588⟩,
  ⟨4782564,4999191⟩,
  ⟨4782151,4998794⟩,
  ⟨4781739,4998398⟩,
  ⟨4781327,4998002⟩,
  ⟨4780915,4997607⟩,
  ⟨4780504,4997212⟩,
  ⟨4780093,4996817⟩,
  ⟨4779682,4996423⟩,
  ⟨4779272,4996029⟩,
  ⟨4778862,4995635⟩,
  ⟨4778453,4995242⟩,
  ⟨4778044,4994849⟩,
  ⟨4777636,4994457⟩,
  ⟨4777227,4994065⟩,
  ⟨4776820,4993673⟩,
  ⟨4776412,4993281⟩,
  ⟨4776005,4992890⟩,
  ⟨4775598,4992500⟩,
  ⟨4775192,4992110⟩,
  ⟨4774786,4991720⟩
]

theorem screenB541500Block00960_00992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00960 screenB541500Boundary00992 screenB541500Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 960 screenB541500Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00992_01024 : List CellEndpoint := [
  ⟨4774380,4991330⟩,
  ⟨4773975,4990941⟩,
  ⟨4773571,4990552⟩,
  ⟨4773166,4990164⟩,
  ⟨4772762,4989776⟩,
  ⟨4772358,4989388⟩,
  ⟨4771955,4989000⟩,
  ⟨4771552,4988613⟩,
  ⟨4771150,4988227⟩,
  ⟨4770747,4987841⟩,
  ⟨4770345,4987455⟩,
  ⟨4769944,4987069⟩,
  ⟨4769543,4986684⟩,
  ⟨4769142,4986299⟩,
  ⟨4768742,4985914⟩,
  ⟨4768342,4985530⟩,
  ⟨4767942,4985147⟩,
  ⟨4767543,4984763⟩,
  ⟨4767144,4984380⟩,
  ⟨4766746,4983997⟩,
  ⟨4766347,4983615⟩,
  ⟨4765950,4983233⟩,
  ⟨4765552,4982851⟩,
  ⟨4765155,4982470⟩,
  ⟨4764758,4982089⟩,
  ⟨4764362,4981708⟩,
  ⟨4763966,4981328⟩,
  ⟨4763570,4980948⟩,
  ⟨4763175,4980568⟩,
  ⟨4762780,4980189⟩,
  ⟨4762386,4979810⟩,
  ⟨4761991,4979432⟩
]

theorem screenB541500Block00992_01024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00992 screenB541500Boundary01024 screenB541500Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 992 screenB541500Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows00000_00064 : List CellEndpoint := screenB541500Rows00000_00032++screenB541500Rows00032_00064
theorem screenB541500Block00000_00064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary00064 screenB541500Rows00000_00064 :=
  screenB541500Block00000_00032.append screenB541500Block00032_00064

def screenB541500Rows00064_00128 : List CellEndpoint := screenB541500Rows00064_00096++screenB541500Rows00096_00128
theorem screenB541500Block00064_00128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00064 screenB541500Boundary00128 screenB541500Rows00064_00128 :=
  screenB541500Block00064_00096.append screenB541500Block00096_00128

def screenB541500Rows00000_00128 : List CellEndpoint := screenB541500Rows00000_00064++screenB541500Rows00064_00128
theorem screenB541500Block00000_00128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary00128 screenB541500Rows00000_00128 :=
  screenB541500Block00000_00064.append screenB541500Block00064_00128

def screenB541500Rows00128_00192 : List CellEndpoint := screenB541500Rows00128_00160++screenB541500Rows00160_00192
theorem screenB541500Block00128_00192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00128 screenB541500Boundary00192 screenB541500Rows00128_00192 :=
  screenB541500Block00128_00160.append screenB541500Block00160_00192

def screenB541500Rows00192_00256 : List CellEndpoint := screenB541500Rows00192_00224++screenB541500Rows00224_00256
theorem screenB541500Block00192_00256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00192 screenB541500Boundary00256 screenB541500Rows00192_00256 :=
  screenB541500Block00192_00224.append screenB541500Block00224_00256

def screenB541500Rows00128_00256 : List CellEndpoint := screenB541500Rows00128_00192++screenB541500Rows00192_00256
theorem screenB541500Block00128_00256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00128 screenB541500Boundary00256 screenB541500Rows00128_00256 :=
  screenB541500Block00128_00192.append screenB541500Block00192_00256

def screenB541500Rows00000_00256 : List CellEndpoint := screenB541500Rows00000_00128++screenB541500Rows00128_00256
theorem screenB541500Block00000_00256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary00256 screenB541500Rows00000_00256 :=
  screenB541500Block00000_00128.append screenB541500Block00128_00256

def screenB541500Rows00256_00320 : List CellEndpoint := screenB541500Rows00256_00288++screenB541500Rows00288_00320
theorem screenB541500Block00256_00320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00256 screenB541500Boundary00320 screenB541500Rows00256_00320 :=
  screenB541500Block00256_00288.append screenB541500Block00288_00320

def screenB541500Rows00320_00384 : List CellEndpoint := screenB541500Rows00320_00352++screenB541500Rows00352_00384
theorem screenB541500Block00320_00384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00320 screenB541500Boundary00384 screenB541500Rows00320_00384 :=
  screenB541500Block00320_00352.append screenB541500Block00352_00384

def screenB541500Rows00256_00384 : List CellEndpoint := screenB541500Rows00256_00320++screenB541500Rows00320_00384
theorem screenB541500Block00256_00384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00256 screenB541500Boundary00384 screenB541500Rows00256_00384 :=
  screenB541500Block00256_00320.append screenB541500Block00320_00384

def screenB541500Rows00384_00448 : List CellEndpoint := screenB541500Rows00384_00416++screenB541500Rows00416_00448
theorem screenB541500Block00384_00448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00384 screenB541500Boundary00448 screenB541500Rows00384_00448 :=
  screenB541500Block00384_00416.append screenB541500Block00416_00448

def screenB541500Rows00448_00512 : List CellEndpoint := screenB541500Rows00448_00480++screenB541500Rows00480_00512
theorem screenB541500Block00448_00512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00448 screenB541500Boundary00512 screenB541500Rows00448_00512 :=
  screenB541500Block00448_00480.append screenB541500Block00480_00512

def screenB541500Rows00384_00512 : List CellEndpoint := screenB541500Rows00384_00448++screenB541500Rows00448_00512
theorem screenB541500Block00384_00512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00384 screenB541500Boundary00512 screenB541500Rows00384_00512 :=
  screenB541500Block00384_00448.append screenB541500Block00448_00512

def screenB541500Rows00256_00512 : List CellEndpoint := screenB541500Rows00256_00384++screenB541500Rows00384_00512
theorem screenB541500Block00256_00512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00256 screenB541500Boundary00512 screenB541500Rows00256_00512 :=
  screenB541500Block00256_00384.append screenB541500Block00384_00512

def screenB541500Rows00000_00512 : List CellEndpoint := screenB541500Rows00000_00256++screenB541500Rows00256_00512
theorem screenB541500Block00000_00512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary00512 screenB541500Rows00000_00512 :=
  screenB541500Block00000_00256.append screenB541500Block00256_00512

def screenB541500Rows00512_00576 : List CellEndpoint := screenB541500Rows00512_00544++screenB541500Rows00544_00576
theorem screenB541500Block00512_00576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00512 screenB541500Boundary00576 screenB541500Rows00512_00576 :=
  screenB541500Block00512_00544.append screenB541500Block00544_00576

def screenB541500Rows00576_00640 : List CellEndpoint := screenB541500Rows00576_00608++screenB541500Rows00608_00640
theorem screenB541500Block00576_00640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00576 screenB541500Boundary00640 screenB541500Rows00576_00640 :=
  screenB541500Block00576_00608.append screenB541500Block00608_00640

def screenB541500Rows00512_00640 : List CellEndpoint := screenB541500Rows00512_00576++screenB541500Rows00576_00640
theorem screenB541500Block00512_00640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00512 screenB541500Boundary00640 screenB541500Rows00512_00640 :=
  screenB541500Block00512_00576.append screenB541500Block00576_00640

def screenB541500Rows00640_00704 : List CellEndpoint := screenB541500Rows00640_00672++screenB541500Rows00672_00704
theorem screenB541500Block00640_00704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00640 screenB541500Boundary00704 screenB541500Rows00640_00704 :=
  screenB541500Block00640_00672.append screenB541500Block00672_00704

def screenB541500Rows00704_00768 : List CellEndpoint := screenB541500Rows00704_00736++screenB541500Rows00736_00768
theorem screenB541500Block00704_00768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00704 screenB541500Boundary00768 screenB541500Rows00704_00768 :=
  screenB541500Block00704_00736.append screenB541500Block00736_00768

def screenB541500Rows00640_00768 : List CellEndpoint := screenB541500Rows00640_00704++screenB541500Rows00704_00768
theorem screenB541500Block00640_00768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00640 screenB541500Boundary00768 screenB541500Rows00640_00768 :=
  screenB541500Block00640_00704.append screenB541500Block00704_00768

def screenB541500Rows00512_00768 : List CellEndpoint := screenB541500Rows00512_00640++screenB541500Rows00640_00768
theorem screenB541500Block00512_00768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00512 screenB541500Boundary00768 screenB541500Rows00512_00768 :=
  screenB541500Block00512_00640.append screenB541500Block00640_00768

def screenB541500Rows00768_00832 : List CellEndpoint := screenB541500Rows00768_00800++screenB541500Rows00800_00832
theorem screenB541500Block00768_00832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00768 screenB541500Boundary00832 screenB541500Rows00768_00832 :=
  screenB541500Block00768_00800.append screenB541500Block00800_00832

def screenB541500Rows00832_00896 : List CellEndpoint := screenB541500Rows00832_00864++screenB541500Rows00864_00896
theorem screenB541500Block00832_00896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00832 screenB541500Boundary00896 screenB541500Rows00832_00896 :=
  screenB541500Block00832_00864.append screenB541500Block00864_00896

def screenB541500Rows00768_00896 : List CellEndpoint := screenB541500Rows00768_00832++screenB541500Rows00832_00896
theorem screenB541500Block00768_00896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00768 screenB541500Boundary00896 screenB541500Rows00768_00896 :=
  screenB541500Block00768_00832.append screenB541500Block00832_00896

def screenB541500Rows00896_00960 : List CellEndpoint := screenB541500Rows00896_00928++screenB541500Rows00928_00960
theorem screenB541500Block00896_00960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00896 screenB541500Boundary00960 screenB541500Rows00896_00960 :=
  screenB541500Block00896_00928.append screenB541500Block00928_00960

def screenB541500Rows00960_01024 : List CellEndpoint := screenB541500Rows00960_00992++screenB541500Rows00992_01024
theorem screenB541500Block00960_01024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00960 screenB541500Boundary01024 screenB541500Rows00960_01024 :=
  screenB541500Block00960_00992.append screenB541500Block00992_01024

def screenB541500Rows00896_01024 : List CellEndpoint := screenB541500Rows00896_00960++screenB541500Rows00960_01024
theorem screenB541500Block00896_01024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00896 screenB541500Boundary01024 screenB541500Rows00896_01024 :=
  screenB541500Block00896_00960.append screenB541500Block00960_01024

def screenB541500Rows00768_01024 : List CellEndpoint := screenB541500Rows00768_00896++screenB541500Rows00896_01024
theorem screenB541500Block00768_01024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00768 screenB541500Boundary01024 screenB541500Rows00768_01024 :=
  screenB541500Block00768_00896.append screenB541500Block00896_01024

def screenB541500Rows00512_01024 : List CellEndpoint := screenB541500Rows00512_00768++screenB541500Rows00768_01024
theorem screenB541500Block00512_01024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00512 screenB541500Boundary01024 screenB541500Rows00512_01024 :=
  screenB541500Block00512_00768.append screenB541500Block00768_01024

def screenB541500Rows00000_01024 : List CellEndpoint := screenB541500Rows00000_00512++screenB541500Rows00512_01024
theorem screenB541500Block00000_01024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary01024 screenB541500Rows00000_01024 :=
  screenB541500Block00000_00512.append screenB541500Block00512_01024

end V8.RealModel.ScreenGrid
