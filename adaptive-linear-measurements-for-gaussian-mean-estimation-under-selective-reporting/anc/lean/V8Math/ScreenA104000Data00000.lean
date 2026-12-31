import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows00000_00032 : List CellEndpoint := [
  ⟨6799234,8000000⟩,
  ⟨6596596,6955795⟩,
  ⟨6475244,6757667⟩,
  ⟨6387806,6639139⟩,
  ⟨6319188,6553796⟩,
  ⟨6262590,6486858⟩,
  ⟨6214353,6431671⟩,
  ⟨6172278,6384655⟩,
  ⟨6134937,6343659⟩,
  ⟨6101350,6307287⟩,
  ⟨6070814,6274580⟩,
  ⟨6042809,6244852⟩,
  ⟨6016937,6217595⟩,
  ⟨5992889,6192419⟩,
  ⟨5970418,6169022⟩,
  ⟨5949324,6147164⟩,
  ⟨5929445,6126651⟩,
  ⟨5910645,6107321⟩,
  ⟨5892808,6089043⟩,
  ⟨5875840,6071705⟩,
  ⟨5859656,6055213⟩,
  ⟨5844185,6039486⟩,
  ⟨5829366,6024455⟩,
  ⟨5815144,6010058⟩,
  ⟨5801472,5996244⟩,
  ⟨5788307,5982965⟩,
  ⟨5775613,5970180⟩,
  ⟨5763355,5957854⟩,
  ⟨5751503,5945952⟩,
  ⟨5740032,5934447⟩,
  ⟨5728916,5923312⟩,
  ⟨5718133,5912523⟩
]

theorem screenA104000Block00000_00032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary00032 screenA104000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 0 screenA104000Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00032_00064 : List CellEndpoint := [
  ⟨5707664,5902059⟩,
  ⟨5697490,5891900⟩,
  ⟨5687595,5882028⟩,
  ⟨5677963,5872427⟩,
  ⟨5668579,5863083⟩,
  ⟨5659432,5853981⟩,
  ⟨5650509,5845109⟩,
  ⟨5641799,5836455⟩,
  ⟨5633292,5828009⟩,
  ⟨5624979,5819759⟩,
  ⟨5616849,5811698⟩,
  ⟨5608896,5803817⟩,
  ⟨5601111,5796106⟩,
  ⟨5593488,5788560⟩,
  ⟨5586019,5781171⟩,
  ⟨5578698,5773931⟩,
  ⟨5571519,5766836⟩,
  ⟨5564476,5759879⟩,
  ⟨5557565,5753055⟩,
  ⟨5550781,5746359⟩,
  ⟨5544118,5739785⟩,
  ⟨5537572,5733330⟩,
  ⟨5531139,5726989⟩,
  ⟨5524815,5720757⟩,
  ⟨5518597,5714632⟩,
  ⟨5512480,5708609⟩,
  ⟨5506461,5702685⟩,
  ⟨5500538,5696856⟩,
  ⟨5494706,5691120⟩,
  ⟨5488964,5685474⟩,
  ⟨5483308,5679914⟩,
  ⟨5477736,5674438⟩
]

theorem screenA104000Block00032_00064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00032 screenA104000Boundary00064 screenA104000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 32 screenA104000Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00064_00096 : List CellEndpoint := [
  ⟨5472245,5669043⟩,
  ⟨5466833,5663727⟩,
  ⟨5461497,5658488⟩,
  ⟨5456235,5653323⟩,
  ⟨5451046,5648230⟩,
  ⟨5445927,5643208⟩,
  ⟨5440876,5638253⟩,
  ⟨5435891,5633365⟩,
  ⟨5430970,5628541⟩,
  ⟨5426113,5623780⟩,
  ⟨5421317,5619080⟩,
  ⟨5416580,5614439⟩,
  ⟨5411901,5609856⟩,
  ⟨5407280,5605330⟩,
  ⟨5402713,5600859⟩,
  ⟨5398200,5596441⟩,
  ⟨5393740,5592076⟩,
  ⟨5389331,5587762⟩,
  ⟨5384972,5583497⟩,
  ⟨5380662,5579281⟩,
  ⟨5376400,5575113⟩,
  ⟨5372185,5570991⟩,
  ⟨5368015,5566915⟩,
  ⟨5363890,5562883⟩,
  ⟨5359809,5558894⟩,
  ⟨5355770,5554948⟩,
  ⟨5351773,5551043⟩,
  ⟨5347818,5547179⟩,
  ⟨5343902,5543355⟩,
  ⟨5340025,5539569⟩,
  ⟨5336187,5535822⟩,
  ⟨5332386,5532112⟩
]

theorem screenA104000Block00064_00096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00064 screenA104000Boundary00096 screenA104000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 64 screenA104000Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00096_00128 : List CellEndpoint := [
  ⟨5328623,5528438⟩,
  ⟨5324895,5524800⟩,
  ⟨5321203,5521198⟩,
  ⟨5317546,5517629⟩,
  ⟨5313923,5514095⟩,
  ⟨5310333,5510593⟩,
  ⟨5306776,5507124⟩,
  ⟨5303251,5503687⟩,
  ⟨5299757,5500281⟩,
  ⟨5296295,5496905⟩,
  ⟨5292863,5493560⟩,
  ⟨5289461,5490244⟩,
  ⟨5286088,5486957⟩,
  ⟨5282744,5483699⟩,
  ⟨5279428,5480468⟩,
  ⟨5276140,5477265⟩,
  ⟨5272880,5474089⟩,
  ⟨5269646,5470940⟩,
  ⟨5266439,5467816⟩,
  ⟨5263258,5464719⟩,
  ⟨5260102,5461646⟩,
  ⟨5256971,5458598⟩,
  ⟨5253865,5455575⟩,
  ⟨5250783,5452575⟩,
  ⟨5247726,5449599⟩,
  ⟨5244691,5446646⟩,
  ⟨5241680,5443716⟩,
  ⟨5238692,5440809⟩,
  ⟨5235726,5437923⟩,
  ⟨5232782,5435060⟩,
  ⟨5229860,5432218⟩,
  ⟨5226959,5429396⟩
]

theorem screenA104000Block00096_00128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00096 screenA104000Boundary00128 screenA104000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 96 screenA104000Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00128_00160 : List CellEndpoint := [
  ⟨5224079,5426596⟩,
  ⟨5221220,5423816⟩,
  ⟨5218382,5421056⟩,
  ⟨5215564,5418316⟩,
  ⟨5212765,5415596⟩,
  ⟨5209987,5412895⟩,
  ⟨5207227,5410212⟩,
  ⟨5204486,5407549⟩,
  ⟨5201765,5404904⟩,
  ⟨5199061,5402277⟩,
  ⟨5196376,5399668⟩,
  ⟨5193709,5397077⟩,
  ⟨5191060,5394503⟩,
  ⟨5188428,5391946⟩,
  ⟨5185813,5389406⟩,
  ⟨5183215,5386883⟩,
  ⟨5180634,5384377⟩,
  ⟨5178070,5381886⟩,
  ⟨5175522,5379412⟩,
  ⟨5172990,5376953⟩,
  ⟨5170473,5374511⟩,
  ⟨5167973,5372083⟩,
  ⟨5165488,5369671⟩,
  ⟨5163019,5367274⟩,
  ⟨5160564,5364891⟩,
  ⟨5158124,5362524⟩,
  ⟨5155700,5360170⟩,
  ⟨5153289,5357831⟩,
  ⟨5150893,5355507⟩,
  ⟨5148511,5353196⟩,
  ⟨5146144,5350898⟩,
  ⟨5143790,5348615⟩
]

theorem screenA104000Block00128_00160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00128 screenA104000Boundary00160 screenA104000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 128 screenA104000Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00160_00192 : List CellEndpoint := [
  ⟨5141449,5346344⟩,
  ⟨5139123,5344087⟩,
  ⟨5136809,5341843⟩,
  ⟨5134509,5339612⟩,
  ⟨5132222,5337394⟩,
  ⟨5129947,5335189⟩,
  ⟨5127686,5332995⟩,
  ⟨5125436,5330815⟩,
  ⟨5123200,5328646⟩,
  ⟨5120976,5326490⟩,
  ⟨5118763,5324345⟩,
  ⟨5116563,5322212⟩,
  ⟨5114375,5320091⟩,
  ⟨5112198,5317981⟩,
  ⟨5110033,5315883⟩,
  ⟨5107880,5313796⟩,
  ⟨5105738,5311720⟩,
  ⟨5103607,5309655⟩,
  ⟨5101487,5307601⟩,
  ⟨5099378,5305557⟩,
  ⟨5097280,5303525⟩,
  ⟨5095193,5301503⟩,
  ⟨5093117,5299491⟩,
  ⟨5091051,5297490⟩,
  ⟨5088995,5295498⟩,
  ⟨5086950,5293517⟩,
  ⟨5084915,5291546⟩,
  ⟨5082890,5289585⟩,
  ⟨5080875,5287634⟩,
  ⟨5078870,5285692⟩,
  ⟨5076875,5283760⟩,
  ⟨5074889,5281837⟩
]

theorem screenA104000Block00160_00192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00160 screenA104000Boundary00192 screenA104000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 160 screenA104000Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00192_00224 : List CellEndpoint := [
  ⟨5072913,5279924⟩,
  ⟨5070947,5278020⟩,
  ⟨5068990,5276125⟩,
  ⟨5067042,5274239⟩,
  ⟨5065104,5272363⟩,
  ⟨5063174,5270495⟩,
  ⟨5061254,5268636⟩,
  ⟨5059343,5266786⟩,
  ⟨5057440,5264944⟩,
  ⟨5055546,5263111⟩,
  ⟨5053661,5261287⟩,
  ⟨5051785,5259471⟩,
  ⟨5049917,5257663⟩,
  ⟨5048057,5255864⟩,
  ⟨5046206,5254073⟩,
  ⟨5044363,5252290⟩,
  ⟨5042529,5250515⟩,
  ⟨5040702,5248748⟩,
  ⟨5038884,5246988⟩,
  ⟨5037073,5245237⟩,
  ⟨5035271,5243493⟩,
  ⟨5033476,5241757⟩,
  ⟨5031689,5240029⟩,
  ⟨5029910,5238308⟩,
  ⟨5028139,5236595⟩,
  ⟨5026375,5234889⟩,
  ⟨5024618,5233190⟩,
  ⟨5022869,5231498⟩,
  ⟨5021127,5229814⟩,
  ⟨5019393,5228137⟩,
  ⟨5017666,5226467⟩,
  ⟨5015946,5224804⟩
]

theorem screenA104000Block00192_00224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00192 screenA104000Boundary00224 screenA104000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 192 screenA104000Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00224_00256 : List CellEndpoint := [
  ⟨5014233,5223148⟩,
  ⟨5012527,5221499⟩,
  ⟨5010828,5219856⟩,
  ⟨5009137,5218221⟩,
  ⟨5007452,5216592⟩,
  ⟨5005773,5214969⟩,
  ⟨5004102,5213354⟩,
  ⟨5002437,5211745⟩,
  ⟨5000779,5210142⟩,
  ⟨4999128,5208546⟩,
  ⟨4997483,5206956⟩,
  ⟨4995844,5205373⟩,
  ⟨4994212,5203795⟩,
  ⟨4992587,5202225⟩,
  ⟨4990967,5200660⟩,
  ⟨4989354,5199101⟩,
  ⟨4987747,5197548⟩,
  ⟨4986147,5196002⟩,
  ⟨4984552,5194461⟩,
  ⟨4982964,5192927⟩,
  ⟨4981381,5191398⟩,
  ⟨4979805,5189875⟩,
  ⟨4978234,5188358⟩,
  ⟨4976670,5186846⟩,
  ⟨4975111,5185340⟩,
  ⟨4973558,5183840⟩,
  ⟨4972011,5182346⟩,
  ⟨4970469,5180857⟩,
  ⟨4968933,5179374⟩,
  ⟨4967403,5177896⟩,
  ⟨4965878,5176423⟩,
  ⟨4964359,5174956⟩
]

theorem screenA104000Block00224_00256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00224 screenA104000Boundary00256 screenA104000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 224 screenA104000Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00256_00288 : List CellEndpoint := [
  ⟨4962846,5173494⟩,
  ⟨4961337,5172038⟩,
  ⟨4959835,5170587⟩,
  ⟨4958337,5169141⟩,
  ⟨4956845,5167700⟩,
  ⟨4955358,5166265⟩,
  ⟨4953877,5164834⟩,
  ⟨4952400,5163409⟩,
  ⟨4950929,5161989⟩,
  ⟨4949463,5160573⟩,
  ⟨4948002,5159163⟩,
  ⟨4946546,5157758⟩,
  ⟨4945096,5156357⟩,
  ⟨4943650,5154962⟩,
  ⟨4942209,5153571⟩,
  ⟨4940773,5152185⟩,
  ⟨4939342,5150803⟩,
  ⟨4937916,5149427⟩,
  ⟨4936494,5148055⟩,
  ⟨4935077,5146688⟩,
  ⟨4933666,5145325⟩,
  ⟨4932258,5143967⟩,
  ⟨4930856,5142614⟩,
  ⟨4929458,5141265⟩,
  ⟨4928065,5139921⟩,
  ⟨4926676,5138581⟩,
  ⟨4925292,5137245⟩,
  ⟨4923912,5135914⟩,
  ⟨4922537,5134587⟩,
  ⟨4921167,5133265⟩,
  ⟨4919800,5131947⟩,
  ⟨4918439,5130633⟩
]

theorem screenA104000Block00256_00288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00256 screenA104000Boundary00288 screenA104000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 256 screenA104000Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00288_00320 : List CellEndpoint := [
  ⟨4917081,5129324⟩,
  ⟨4915728,5128018⟩,
  ⟨4914379,5126717⟩,
  ⟨4913035,5125420⟩,
  ⟨4911695,5124128⟩,
  ⟨4910359,5122839⟩,
  ⟨4909027,5121554⟩,
  ⟨4907699,5120274⟩,
  ⟨4906376,5118998⟩,
  ⟨4905056,5117725⟩,
  ⟨4903741,5116457⟩,
  ⟨4902430,5115192⟩,
  ⟨4901123,5113932⟩,
  ⟨4899819,5112675⟩,
  ⟨4898520,5111422⟩,
  ⟨4897225,5110173⟩,
  ⟨4895934,5108928⟩,
  ⟨4894646,5107687⟩,
  ⟨4893363,5106449⟩,
  ⟨4892083,5105215⟩,
  ⟨4890807,5103985⟩,
  ⟨4889535,5102759⟩,
  ⟨4888267,5101536⟩,
  ⟨4887003,5100317⟩,
  ⟨4885742,5099102⟩,
  ⟨4884485,5097890⟩,
  ⟨4883232,5096682⟩,
  ⟨4881982,5095478⟩,
  ⟨4880736,5094277⟩,
  ⟨4879494,5093079⟩,
  ⟨4878255,5091885⟩,
  ⟨4877020,5090695⟩
]

theorem screenA104000Block00288_00320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00288 screenA104000Boundary00320 screenA104000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 288 screenA104000Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00320_00352 : List CellEndpoint := [
  ⟨4875789,5089508⟩,
  ⟨4874561,5088324⟩,
  ⟨4873336,5087144⟩,
  ⟨4872115,5085968⟩,
  ⟨4870898,5084794⟩,
  ⟨4869684,5083624⟩,
  ⟨4868473,5082458⟩,
  ⟨4867266,5081294⟩,
  ⟨4866062,5080134⟩,
  ⟨4864862,5078978⟩,
  ⟨4863665,5077824⟩,
  ⟨4862471,5076674⟩,
  ⟨4861281,5075527⟩,
  ⟨4860094,5074383⟩,
  ⟨4858910,5073243⟩,
  ⟨4857729,5072105⟩,
  ⟨4856552,5070971⟩,
  ⟨4855378,5069840⟩,
  ⟨4854207,5068712⟩,
  ⟨4853039,5067587⟩,
  ⟨4851875,5066465⟩,
  ⟨4850713,5065347⟩,
  ⟨4849555,5064231⟩,
  ⟨4848400,5063118⟩,
  ⟨4847248,5062009⟩,
  ⟨4846099,5060902⟩,
  ⟨4844953,5059798⟩,
  ⟨4843810,5058698⟩,
  ⟨4842671,5057600⟩,
  ⟨4841534,5056505⟩,
  ⟨4840400,5055413⟩,
  ⟨4839269,5054324⟩
]

theorem screenA104000Block00320_00352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00320 screenA104000Boundary00352 screenA104000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 320 screenA104000Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00352_00384 : List CellEndpoint := [
  ⟨4838141,5053238⟩,
  ⟨4837017,5052155⟩,
  ⟨4835895,5051074⟩,
  ⟨4834776,5049996⟩,
  ⟨4833659,5048922⟩,
  ⟨4832546,5047850⟩,
  ⟨4831436,5046780⟩,
  ⟨4830328,5045714⟩,
  ⟨4829223,5044650⟩,
  ⟨4828122,5043589⟩,
  ⟨4827022,5042531⟩,
  ⟨4825926,5041476⟩,
  ⟨4824833,5040423⟩,
  ⟨4823742,5039373⟩,
  ⟨4822654,5038325⟩,
  ⟨4821569,5037281⟩,
  ⟨4820486,5036238⟩,
  ⟨4819406,5035199⟩,
  ⟨4818329,5034162⟩,
  ⟨4817255,5033128⟩,
  ⟨4816183,5032096⟩,
  ⟨4815114,5031067⟩,
  ⟨4814047,5030040⟩,
  ⟨4812983,5029016⟩,
  ⟨4811922,5027995⟩,
  ⟨4810863,5026976⟩,
  ⟨4809807,5025959⟩,
  ⟨4808754,5024945⟩,
  ⟨4807703,5023934⟩,
  ⟨4806654,5022925⟩,
  ⟨4805608,5021918⟩,
  ⟨4804565,5020914⟩
]

theorem screenA104000Block00352_00384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00352 screenA104000Boundary00384 screenA104000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 352 screenA104000Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00384_00416 : List CellEndpoint := [
  ⟨4803524,5019912⟩,
  ⟨4802486,5018913⟩,
  ⟨4801450,5017916⟩,
  ⟨4800416,5016922⟩,
  ⟨4799385,5015929⟩,
  ⟨4798357,5014940⟩,
  ⟨4797330,5013952⟩,
  ⟨4796307,5012967⟩,
  ⟨4795285,5011985⟩,
  ⟨4794266,5011004⟩,
  ⟨4793250,5010026⟩,
  ⟨4792236,5009051⟩,
  ⟨4791224,5008077⟩,
  ⟨4790215,5007106⟩,
  ⟨4789207,5006137⟩,
  ⟨4788203,5005170⟩,
  ⟨4787200,5004206⟩,
  ⟨4786200,5003244⟩,
  ⟨4785202,5002284⟩,
  ⟨4784206,5001326⟩,
  ⟨4783213,5000371⟩,
  ⟨4782222,4999417⟩,
  ⟨4781233,4998466⟩,
  ⟨4780247,4997517⟩,
  ⟨4779262,4996570⟩,
  ⟨4778280,4995626⟩,
  ⟨4777300,4994683⟩,
  ⟨4776322,4993743⟩,
  ⟨4775347,4992804⟩,
  ⟨4774373,4991868⟩,
  ⟨4773402,4990934⟩,
  ⟨4772433,4990002⟩
]

theorem screenA104000Block00384_00416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00384 screenA104000Boundary00416 screenA104000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 384 screenA104000Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00416_00448 : List CellEndpoint := [
  ⟨4771466,4989072⟩,
  ⟨4770501,4988144⟩,
  ⟨4769539,4987219⟩,
  ⟨4768578,4986295⟩,
  ⟨4767620,4985373⟩,
  ⟨4766663,4984454⟩,
  ⟨4765709,4983536⟩,
  ⟨4764757,4982621⟩,
  ⟨4763807,4981707⟩,
  ⟨4762859,4980795⟩,
  ⟨4761913,4979886⟩,
  ⟨4760969,4978978⟩,
  ⟨4760027,4978072⟩,
  ⟨4759087,4977169⟩,
  ⟨4758149,4976267⟩,
  ⟨4757213,4975367⟩,
  ⟨4756279,4974469⟩,
  ⟨4755347,4973573⟩,
  ⟨4754417,4972679⟩,
  ⟨4753489,4971787⟩,
  ⟨4752563,4970897⟩,
  ⟨4751639,4970009⟩,
  ⟨4750717,4969122⟩,
  ⟨4749797,4968238⟩,
  ⟨4748879,4967355⟩,
  ⟨4747962,4966474⟩,
  ⟨4747048,4965595⟩,
  ⟨4746135,4964718⟩,
  ⟨4745225,4963843⟩,
  ⟨4744316,4962969⟩,
  ⟨4743409,4962098⟩,
  ⟨4742504,4961228⟩
]

theorem screenA104000Block00416_00448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00416 screenA104000Boundary00448 screenA104000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 416 screenA104000Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00448_00480 : List CellEndpoint := [
  ⟨4741601,4960360⟩,
  ⟨4740700,4959493⟩,
  ⟨4739800,4958629⟩,
  ⟨4738902,4957766⟩,
  ⟨4738007,4956905⟩,
  ⟨4737113,4956046⟩,
  ⟨4736220,4955189⟩,
  ⟨4735330,4954333⟩,
  ⟨4734441,4953479⟩,
  ⟨4733555,4952627⟩,
  ⟨4732670,4951777⟩,
  ⟨4731786,4950928⟩,
  ⟨4730905,4950081⟩,
  ⟨4730025,4949235⟩,
  ⟨4729147,4948392⟩,
  ⟨4728271,4947550⟩,
  ⟨4727396,4946710⟩,
  ⟨4726524,4945871⟩,
  ⟨4725653,4945034⟩,
  ⟨4724783,4944199⟩,
  ⟨4723916,4943365⟩,
  ⟨4723050,4942533⟩,
  ⟨4722186,4941703⟩,
  ⟨4721323,4940874⟩,
  ⟨4720462,4940047⟩,
  ⟨4719603,4939222⟩,
  ⟨4718745,4938398⟩,
  ⟨4717890,4937576⟩,
  ⟨4717035,4936755⟩,
  ⟨4716183,4935936⟩,
  ⟨4715332,4935119⟩,
  ⟨4714483,4934303⟩
]

theorem screenA104000Block00448_00480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00448 screenA104000Boundary00480 screenA104000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 448 screenA104000Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00480_00512 : List CellEndpoint := [
  ⟨4713635,4933489⟩,
  ⟨4712789,4932676⟩,
  ⟨4711945,4931865⟩,
  ⟨4711102,4931056⟩,
  ⟨4710260,4930248⟩,
  ⟨4709421,4929441⟩,
  ⟨4708583,4928636⟩,
  ⟨4707746,4927833⟩,
  ⟨4706911,4927031⟩,
  ⟨4706078,4926231⟩,
  ⟨4705246,4925432⟩,
  ⟨4704416,4924635⟩,
  ⟨4703588,4923839⟩,
  ⟨4702760,4923044⟩,
  ⟨4701935,4922252⟩,
  ⟨4701111,4921460⟩,
  ⟨4700288,4920670⟩,
  ⟨4699467,4919882⟩,
  ⟨4698648,4919095⟩,
  ⟨4697830,4918310⟩,
  ⟨4697014,4917526⟩,
  ⟨4696199,4916743⟩,
  ⟨4695385,4915962⟩,
  ⟨4694573,4915182⟩,
  ⟨4693763,4914404⟩,
  ⟨4692954,4913627⟩,
  ⟨4692146,4912852⟩,
  ⟨4691340,4912078⟩,
  ⟨4690535,4911305⟩,
  ⟨4689732,4910534⟩,
  ⟨4688930,4909765⟩,
  ⟨4688130,4908996⟩
]

theorem screenA104000Block00480_00512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00480 screenA104000Boundary00512 screenA104000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 480 screenA104000Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00000_00064 : List CellEndpoint := screenA104000Rows00000_00032++screenA104000Rows00032_00064
theorem screenA104000Block00000_00064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary00064 screenA104000Rows00000_00064 :=
  screenA104000Block00000_00032.append screenA104000Block00032_00064

def screenA104000Rows00064_00128 : List CellEndpoint := screenA104000Rows00064_00096++screenA104000Rows00096_00128
theorem screenA104000Block00064_00128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00064 screenA104000Boundary00128 screenA104000Rows00064_00128 :=
  screenA104000Block00064_00096.append screenA104000Block00096_00128

def screenA104000Rows00000_00128 : List CellEndpoint := screenA104000Rows00000_00064++screenA104000Rows00064_00128
theorem screenA104000Block00000_00128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary00128 screenA104000Rows00000_00128 :=
  screenA104000Block00000_00064.append screenA104000Block00064_00128

def screenA104000Rows00128_00192 : List CellEndpoint := screenA104000Rows00128_00160++screenA104000Rows00160_00192
theorem screenA104000Block00128_00192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00128 screenA104000Boundary00192 screenA104000Rows00128_00192 :=
  screenA104000Block00128_00160.append screenA104000Block00160_00192

def screenA104000Rows00192_00256 : List CellEndpoint := screenA104000Rows00192_00224++screenA104000Rows00224_00256
theorem screenA104000Block00192_00256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00192 screenA104000Boundary00256 screenA104000Rows00192_00256 :=
  screenA104000Block00192_00224.append screenA104000Block00224_00256

def screenA104000Rows00128_00256 : List CellEndpoint := screenA104000Rows00128_00192++screenA104000Rows00192_00256
theorem screenA104000Block00128_00256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00128 screenA104000Boundary00256 screenA104000Rows00128_00256 :=
  screenA104000Block00128_00192.append screenA104000Block00192_00256

def screenA104000Rows00000_00256 : List CellEndpoint := screenA104000Rows00000_00128++screenA104000Rows00128_00256
theorem screenA104000Block00000_00256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary00256 screenA104000Rows00000_00256 :=
  screenA104000Block00000_00128.append screenA104000Block00128_00256

def screenA104000Rows00256_00320 : List CellEndpoint := screenA104000Rows00256_00288++screenA104000Rows00288_00320
theorem screenA104000Block00256_00320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00256 screenA104000Boundary00320 screenA104000Rows00256_00320 :=
  screenA104000Block00256_00288.append screenA104000Block00288_00320

def screenA104000Rows00320_00384 : List CellEndpoint := screenA104000Rows00320_00352++screenA104000Rows00352_00384
theorem screenA104000Block00320_00384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00320 screenA104000Boundary00384 screenA104000Rows00320_00384 :=
  screenA104000Block00320_00352.append screenA104000Block00352_00384

def screenA104000Rows00256_00384 : List CellEndpoint := screenA104000Rows00256_00320++screenA104000Rows00320_00384
theorem screenA104000Block00256_00384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00256 screenA104000Boundary00384 screenA104000Rows00256_00384 :=
  screenA104000Block00256_00320.append screenA104000Block00320_00384

def screenA104000Rows00384_00448 : List CellEndpoint := screenA104000Rows00384_00416++screenA104000Rows00416_00448
theorem screenA104000Block00384_00448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00384 screenA104000Boundary00448 screenA104000Rows00384_00448 :=
  screenA104000Block00384_00416.append screenA104000Block00416_00448

def screenA104000Rows00448_00512 : List CellEndpoint := screenA104000Rows00448_00480++screenA104000Rows00480_00512
theorem screenA104000Block00448_00512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00448 screenA104000Boundary00512 screenA104000Rows00448_00512 :=
  screenA104000Block00448_00480.append screenA104000Block00480_00512

def screenA104000Rows00384_00512 : List CellEndpoint := screenA104000Rows00384_00448++screenA104000Rows00448_00512
theorem screenA104000Block00384_00512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00384 screenA104000Boundary00512 screenA104000Rows00384_00512 :=
  screenA104000Block00384_00448.append screenA104000Block00448_00512

def screenA104000Rows00256_00512 : List CellEndpoint := screenA104000Rows00256_00384++screenA104000Rows00384_00512
theorem screenA104000Block00256_00512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00256 screenA104000Boundary00512 screenA104000Rows00256_00512 :=
  screenA104000Block00256_00384.append screenA104000Block00384_00512

def screenA104000Rows00000_00512 : List CellEndpoint := screenA104000Rows00000_00256++screenA104000Rows00256_00512
theorem screenA104000Block00000_00512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary00512 screenA104000Rows00000_00512 :=
  screenA104000Block00000_00256.append screenA104000Block00256_00512

end V8.RealModel.ScreenGrid
