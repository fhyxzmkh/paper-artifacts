import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows00000_00032 : List CellEndpoint := [
  ⟨6861680,8000000⟩,
  ⟨6660864,7016900⟩,
  ⟨6540655,6820478⟩,
  ⟨6454066,6703016⟩,
  ⟨6386128,6618463⟩,
  ⟨6330102,6552158⟩,
  ⟨6282360,6497503⟩,
  ⟨6240723,6450946⟩,
  ⟨6203774,6410355⟩,
  ⟨6170544,6374347⟩,
  ⟨6140336,6341970⟩,
  ⟨6112634,6312545⟩,
  ⟨6087045,6285568⟩,
  ⟨6063262,6260653⟩,
  ⟨6041040,6237501⟩,
  ⟨6020182,6215873⟩,
  ⟨6000526,6195576⟩,
  ⟨5981937,6176452⟩,
  ⟨5964304,6158369⟩,
  ⟨5947529,6141218⟩,
  ⟨5931530,6124904⟩,
  ⟨5916238,6109348⟩,
  ⟨5901591,6094481⟩,
  ⟨5887535,6080242⟩,
  ⟨5874023,6066580⟩,
  ⟨5861012,6053447⟩,
  ⟨5848467,6040805⟩,
  ⟨5836354,6028615⟩,
  ⟨5824644,6016847⟩,
  ⟨5813309,6005471⟩,
  ⟨5802326,5994461⟩,
  ⟨5791673,5983794⟩
]

theorem screenA156000Block00000_00032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary00032 screenA156000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 0 screenA156000Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00032_00064 : List CellEndpoint := [
  ⟨5781330,5973449⟩,
  ⟨5771279,5963405⟩,
  ⟨5761504,5953646⟩,
  ⟨5751989,5944156⟩,
  ⟨5742720,5934918⟩,
  ⟨5733685,5925921⟩,
  ⟨5724872,5917152⟩,
  ⟨5716269,5908598⟩,
  ⟨5707867,5900249⟩,
  ⟨5699656,5892096⟩,
  ⟨5691627,5884129⟩,
  ⟨5683773,5876340⟩,
  ⟨5676086,5868720⟩,
  ⟨5668557,5861262⟩,
  ⟨5661182,5853960⟩,
  ⟨5653953,5846806⟩,
  ⟨5646864,5839795⟩,
  ⟨5639911,5832920⟩,
  ⟨5633087,5826177⟩,
  ⟨5626389,5819561⟩,
  ⟨5619810,5813066⟩,
  ⟨5613348,5806688⟩,
  ⟨5606997,5800422⟩,
  ⟨5600754,5794266⟩,
  ⟨5594615,5788214⟩,
  ⟨5588577,5782264⟩,
  ⟨5582636,5776411⟩,
  ⟨5576789,5770653⟩,
  ⟨5571033,5764986⟩,
  ⟨5565365,5759408⟩,
  ⟨5559782,5753916⟩,
  ⟨5554283,5748507⟩
]

theorem screenA156000Block00032_00064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00032 screenA156000Boundary00064 screenA156000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 32 screenA156000Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00064_00096 : List CellEndpoint := [
  ⟨5548863,5743178⟩,
  ⟨5543521,5737927⟩,
  ⟨5538255,5732752⟩,
  ⟨5533062,5727651⟩,
  ⟨5527941,5722621⟩,
  ⟨5522889,5717660⟩,
  ⟨5517904,5712766⟩,
  ⟨5512985,5707938⟩,
  ⟨5508130,5703174⟩,
  ⟨5503336,5698472⟩,
  ⟨5498604,5693830⟩,
  ⟨5493930,5689247⟩,
  ⟨5489313,5684722⟩,
  ⟨5484753,5680252⟩,
  ⟨5480247,5675836⟩,
  ⟨5475794,5671474⟩,
  ⟨5471394,5667163⟩,
  ⟨5467044,5662903⟩,
  ⟨5462743,5658692⟩,
  ⟨5458491,5654529⟩,
  ⟨5454286,5650414⟩,
  ⟨5450128,5646344⟩,
  ⟨5446014,5642319⟩,
  ⟨5441945,5638338⟩,
  ⟨5437919,5634400⟩,
  ⟨5433935,5630503⟩,
  ⟨5429992,5626648⟩,
  ⟨5426090,5622833⟩,
  ⟨5422227,5619057⟩,
  ⟨5418403,5615320⟩,
  ⟨5414618,5611620⟩,
  ⟨5410869,5607958⟩
]

theorem screenA156000Block00064_00096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00064 screenA156000Boundary00096 screenA156000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 64 screenA156000Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00096_00128 : List CellEndpoint := [
  ⟨5407157,5604331⟩,
  ⟨5403480,5600740⟩,
  ⟨5399839,5597183⟩,
  ⟨5396231,5593661⟩,
  ⟨5392658,5590171⟩,
  ⟨5389117,5586715⟩,
  ⟨5385609,5583290⟩,
  ⟨5382133,5579897⟩,
  ⟨5378687,5576535⟩,
  ⟨5375273,5573203⟩,
  ⟨5371888,5569901⟩,
  ⟨5368533,5566628⟩,
  ⟨5365207,5563384⟩,
  ⟨5361909,5560168⟩,
  ⟨5358640,5556979⟩,
  ⟨5355398,5553818⟩,
  ⟨5352183,5550683⟩,
  ⟨5348994,5547575⟩,
  ⟨5345831,5544492⟩,
  ⟨5342694,5541435⟩,
  ⟨5339583,5538402⟩,
  ⟨5336496,5535394⟩,
  ⟨5333433,5532410⟩,
  ⟨5330395,5529450⟩,
  ⟨5327380,5526513⟩,
  ⟨5324388,5523599⟩,
  ⟨5321419,5520708⟩,
  ⟨5318473,5517838⟩,
  ⟨5315549,5514991⟩,
  ⟨5312647,5512165⟩,
  ⟨5309766,5509360⟩,
  ⟨5306906,5506576⟩
]

theorem screenA156000Block00096_00128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00096 screenA156000Boundary00128 screenA156000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 96 screenA156000Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00128_00160 : List CellEndpoint := [
  ⟨5304067,5503813⟩,
  ⟨5301249,5501070⟩,
  ⟨5298451,5498346⟩,
  ⟨5295672,5495643⟩,
  ⟨5292914,5492958⟩,
  ⟨5290174,5490293⟩,
  ⟨5287454,5487647⟩,
  ⟨5284752,5485019⟩,
  ⟨5282069,5482409⟩,
  ⟨5279405,5479817⟩,
  ⟨5276758,5477243⟩,
  ⟨5274129,5474686⟩,
  ⟨5271517,5472146⟩,
  ⟨5268923,5469624⟩,
  ⟨5266346,5467118⟩,
  ⟨5263785,5464629⟩,
  ⟨5261241,5462156⟩,
  ⟨5258714,5459699⟩,
  ⟨5256202,5457258⟩,
  ⟨5253707,5454832⟩,
  ⟨5251227,5452422⟩,
  ⟨5248763,5450028⟩,
  ⟨5246314,5447648⟩,
  ⟨5243880,5445283⟩,
  ⟨5241461,5442933⟩,
  ⟨5239056,5440597⟩,
  ⟨5236667,5438276⟩,
  ⟨5234291,5435968⟩,
  ⟨5231930,5433675⟩,
  ⟨5229583,5431395⟩,
  ⟨5227249,5429129⟩,
  ⟨5224930,5426876⟩
]

theorem screenA156000Block00128_00160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00128 screenA156000Boundary00160 screenA156000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 128 screenA156000Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00160_00192 : List CellEndpoint := [
  ⟨5222623,5424637⟩,
  ⟨5220331,5422411⟩,
  ⟨5218051,5420197⟩,
  ⟨5215784,5417996⟩,
  ⟨5213530,5415808⟩,
  ⟨5211289,5413633⟩,
  ⟨5209061,5411470⟩,
  ⟨5206844,5409319⟩,
  ⟨5204641,5407180⟩,
  ⟨5202449,5405053⟩,
  ⟨5200269,5402937⟩,
  ⟨5198101,5400834⟩,
  ⟨5195945,5398741⟩,
  ⟨5193801,5396661⟩,
  ⟨5191667,5394591⟩,
  ⟨5189546,5392533⟩,
  ⟨5187435,5390485⟩,
  ⟨5185336,5388449⟩,
  ⟨5183247,5386423⟩,
  ⟨5181170,5384408⟩,
  ⟨5179103,5382403⟩,
  ⟨5177047,5380409⟩,
  ⟨5175001,5378425⟩,
  ⟨5172965,5376451⟩,
  ⟨5170940,5374487⟩,
  ⟨5168926,5372534⟩,
  ⟨5166921,5370590⟩,
  ⟨5164926,5368656⟩,
  ⟨5162941,5366731⟩,
  ⟨5160966,5364817⟩,
  ⟨5159000,5362911⟩,
  ⟨5157044,5361015⟩
]

theorem screenA156000Block00160_00192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00160 screenA156000Boundary00192 screenA156000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 160 screenA156000Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00192_00224 : List CellEndpoint := [
  ⟨5155098,5359128⟩,
  ⟨5153161,5357251⟩,
  ⟨5151233,5355382⟩,
  ⟨5149314,5353523⟩,
  ⟨5147405,5351672⟩,
  ⟨5145504,5349831⟩,
  ⟨5143612,5347998⟩,
  ⟨5141730,5346173⟩,
  ⟨5139856,5344358⟩,
  ⟨5137990,5342550⟩,
  ⟨5136133,5340751⟩,
  ⟨5134285,5338961⟩,
  ⟨5132445,5337178⟩,
  ⟨5130614,5335404⟩,
  ⟨5128791,5333638⟩,
  ⟨5126975,5331880⟩,
  ⟨5125169,5330130⟩,
  ⟨5123370,5328388⟩,
  ⟨5121579,5326653⟩,
  ⟨5119796,5324926⟩,
  ⟨5118020,5323207⟩,
  ⟨5116253,5321496⟩,
  ⟨5114493,5319791⟩,
  ⟨5112741,5318095⟩,
  ⟨5110996,5316406⟩,
  ⟨5109259,5314724⟩,
  ⟨5107529,5313049⟩,
  ⟨5105806,5311381⟩,
  ⟨5104091,5309721⟩,
  ⟨5102383,5308067⟩,
  ⟨5100682,5306421⟩,
  ⟨5098988,5304781⟩
]

theorem screenA156000Block00192_00224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00192 screenA156000Boundary00224 screenA156000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 192 screenA156000Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00224_00256 : List CellEndpoint := [
  ⟨5097302,5303149⟩,
  ⟨5095622,5301523⟩,
  ⟨5093949,5299904⟩,
  ⟨5092283,5298291⟩,
  ⟨5090623,5296686⟩,
  ⟨5088971,5295086⟩,
  ⟨5087325,5293494⟩,
  ⟨5085686,5291907⟩,
  ⟨5084053,5290328⟩,
  ⟨5082427,5288754⟩,
  ⟨5080807,5287187⟩,
  ⟨5079194,5285626⟩,
  ⟨5077587,5284071⟩,
  ⟨5075986,5282523⟩,
  ⟨5074392,5280980⟩,
  ⟨5072803,5279444⟩,
  ⟨5071221,5277914⟩,
  ⟨5069645,5276389⟩,
  ⟨5068075,5274870⟩,
  ⟨5066511,5273358⟩,
  ⟨5064953,5271851⟩,
  ⟨5063401,5270350⟩,
  ⟨5061855,5268854⟩,
  ⟨5060314,5267364⟩,
  ⟨5058779,5265880⟩,
  ⟨5057250,5264402⟩,
  ⟨5055727,5262929⟩,
  ⟨5054209,5261461⟩,
  ⟨5052697,5259999⟩,
  ⟨5051191,5258542⟩,
  ⟨5049690,5257091⟩,
  ⟨5048194,5255645⟩
]

theorem screenA156000Block00224_00256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00224 screenA156000Boundary00256 screenA156000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 224 screenA156000Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00256_00288 : List CellEndpoint := [
  ⟨5046704,5254205⟩,
  ⟨5045219,5252769⟩,
  ⟨5043739,5251339⟩,
  ⟨5042265,5249914⟩,
  ⟨5040796,5248494⟩,
  ⟨5039333,5247079⟩,
  ⟨5037874,5245669⟩,
  ⟨5036421,5244265⟩,
  ⟨5034973,5242865⟩,
  ⟨5033529,5241470⟩,
  ⟨5032091,5240080⟩,
  ⟨5030658,5238695⟩,
  ⟨5029230,5237315⟩,
  ⟨5027807,5235939⟩,
  ⟨5026388,5234569⟩,
  ⟨5024975,5233203⟩,
  ⟨5023566,5231842⟩,
  ⟨5022162,5230485⟩,
  ⟨5020763,5229133⟩,
  ⟨5019368,5227786⟩,
  ⟨5017978,5226443⟩,
  ⟨5016593,5225105⟩,
  ⟨5015213,5223771⟩,
  ⟨5013837,5222442⟩,
  ⟨5012465,5221117⟩,
  ⟨5011099,5219797⟩,
  ⟨5009736,5218481⟩,
  ⟨5008378,5217169⟩,
  ⟨5007025,5215862⟩,
  ⟨5005676,5214559⟩,
  ⟨5004331,5213260⟩,
  ⟨5002991,5211965⟩
]

theorem screenA156000Block00256_00288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00256 screenA156000Boundary00288 screenA156000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 256 screenA156000Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00288_00320 : List CellEndpoint := [
  ⟨5001655,5210675⟩,
  ⟨5000323,5209389⟩,
  ⟨4998995,5208107⟩,
  ⟨4997672,5206829⟩,
  ⟨4996353,5205555⟩,
  ⟨4995038,5204285⟩,
  ⟨4993727,5203019⟩,
  ⟨4992421,5201758⟩,
  ⟨4991118,5200500⟩,
  ⟨4989820,5199246⟩,
  ⟨4988525,5197996⟩,
  ⟨4987235,5196750⟩,
  ⟨4985948,5195508⟩,
  ⟨4984666,5194270⟩,
  ⟨4983387,5193036⟩,
  ⟨4982113,5191805⟩,
  ⟨4980842,5190578⟩,
  ⟨4979575,5189355⟩,
  ⟨4978312,5188136⟩,
  ⟨4977052,5186921⟩,
  ⟨4975797,5185709⟩,
  ⟨4974545,5184501⟩,
  ⟨4973297,5183296⟩,
  ⟨4972053,5182095⟩,
  ⟨4970812,5180898⟩,
  ⟨4969575,5179704⟩,
  ⟨4968342,5178514⟩,
  ⟨4967113,5177327⟩,
  ⟨4965887,5176144⟩,
  ⟨4964664,5174964⟩,
  ⟨4963445,5173788⟩,
  ⟨4962230,5172615⟩
]

theorem screenA156000Block00288_00320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00288 screenA156000Boundary00320 screenA156000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 288 screenA156000Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00320_00352 : List CellEndpoint := [
  ⟨4961018,5171446⟩,
  ⟨4959810,5170280⟩,
  ⟨4958605,5169117⟩,
  ⟨4957403,5167958⟩,
  ⟨4956205,5166802⟩,
  ⟨4955011,5165649⟩,
  ⟨4953820,5164500⟩,
  ⟨4952632,5163354⟩,
  ⟨4951447,5162211⟩,
  ⟨4950266,5161072⟩,
  ⟨4949088,5159935⟩,
  ⟨4947914,5158802⟩,
  ⟨4946743,5157673⟩,
  ⟨4945575,5156546⟩,
  ⟨4944410,5155422⟩,
  ⟨4943248,5154302⟩,
  ⟨4942090,5153185⟩,
  ⟨4940935,5152070⟩,
  ⟨4939783,5150959⟩,
  ⟨4938634,5149851⟩,
  ⟨4937488,5148746⟩,
  ⟨4936346,5147644⟩,
  ⟨4935206,5146545⟩,
  ⟨4934070,5145449⟩,
  ⟨4932936,5144356⟩,
  ⟨4931806,5143266⟩,
  ⟨4930678,5142179⟩,
  ⟨4929554,5141094⟩,
  ⟨4928433,5140013⟩,
  ⟨4927314,5138935⟩,
  ⟨4926199,5137859⟩,
  ⟨4925087,5136786⟩
]

theorem screenA156000Block00320_00352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00320 screenA156000Boundary00352 screenA156000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 320 screenA156000Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00352_00384 : List CellEndpoint := [
  ⟨4923977,5135717⟩,
  ⟨4922870,5134650⟩,
  ⟨4921767,5133585⟩,
  ⟨4920666,5132524⟩,
  ⟨4919568,5131465⟩,
  ⟨4918472,5130409⟩,
  ⟨4917380,5129356⟩,
  ⟨4916291,5128306⟩,
  ⟨4915204,5127258⟩,
  ⟨4914120,5126213⟩,
  ⟨4913039,5125171⟩,
  ⟨4911960,5124131⟩,
  ⟨4910885,5123095⟩,
  ⟨4909812,5122060⟩,
  ⟨4908741,5121029⟩,
  ⟨4907674,5120000⟩,
  ⟨4906609,5118973⟩,
  ⟨4905547,5117949⟩,
  ⟨4904487,5116928⟩,
  ⟨4903430,5115910⟩,
  ⟨4902376,5114893⟩,
  ⟨4901324,5113880⟩,
  ⟨4900275,5112869⟩,
  ⟨4899229,5111860⟩,
  ⟨4898185,5110854⟩,
  ⟨4897143,5109851⟩,
  ⟨4896105,5108850⟩,
  ⟨4895068,5107851⟩,
  ⟨4894035,5106855⟩,
  ⟨4893003,5105861⟩,
  ⟨4891974,5104870⟩,
  ⟨4890948,5103881⟩
]

theorem screenA156000Block00352_00384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00352 screenA156000Boundary00384 screenA156000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 352 screenA156000Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00384_00416 : List CellEndpoint := [
  ⟨4889924,5102894⟩,
  ⟨4888903,5101910⟩,
  ⟨4887884,5100929⟩,
  ⟨4886868,5099949⟩,
  ⟨4885854,5098972⟩,
  ⟨4884842,5097998⟩,
  ⟨4883833,5097025⟩,
  ⟨4882826,5096055⟩,
  ⟨4881821,5095087⟩,
  ⟨4880819,5094122⟩,
  ⟨4879819,5093159⟩,
  ⟨4878822,5092198⟩,
  ⟨4877827,5091239⟩,
  ⟨4876834,5090283⟩,
  ⟨4875844,5089329⟩,
  ⟨4874855,5088377⟩,
  ⟨4873869,5087427⟩,
  ⟨4872886,5086480⟩,
  ⟨4871904,5085535⟩,
  ⟨4870925,5084592⟩,
  ⟨4869948,5083651⟩,
  ⟨4868974,5082712⟩,
  ⟨4868001,5081775⟩,
  ⟨4867031,5080841⟩,
  ⟨4866063,5079909⟩,
  ⟨4865097,5078978⟩,
  ⟨4864133,5078050⟩,
  ⟨4863172,5077124⟩,
  ⟨4862212,5076200⟩,
  ⟨4861255,5075279⟩,
  ⟨4860300,5074359⟩,
  ⟨4859347,5073441⟩
]

theorem screenA156000Block00384_00416 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00384 screenA156000Boundary00416 screenA156000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 384 screenA156000Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00416_00448 : List CellEndpoint := [
  ⟨4858396,5072526⟩,
  ⟨4857448,5071612⟩,
  ⟨4856501,5070701⟩,
  ⟨4855556,5069791⟩,
  ⟨4854614,5068884⟩,
  ⟨4853673,5067978⟩,
  ⟨4852735,5067075⟩,
  ⟨4851799,5066173⟩,
  ⟨4850864,5065274⟩,
  ⟨4849932,5064376⟩,
  ⟨4849002,5063480⟩,
  ⟨4848074,5062587⟩,
  ⟨4847147,5061695⟩,
  ⟨4846223,5060805⟩,
  ⟨4845301,5059918⟩,
  ⟨4844381,5059032⟩,
  ⟨4843462,5058148⟩,
  ⟨4842546,5057266⟩,
  ⟨4841632,5056385⟩,
  ⟨4840719,5055507⟩,
  ⟨4839809,5054631⟩,
  ⟨4838900,5053756⟩,
  ⟨4837993,5052883⟩,
  ⟨4837089,5052012⟩,
  ⟨4836186,5051143⟩,
  ⟨4835285,5050276⟩,
  ⟨4834386,5049411⟩,
  ⟨4833488,5048547⟩,
  ⟨4832593,5047685⟩,
  ⟨4831699,5046825⟩,
  ⟨4830808,5045967⟩,
  ⟨4829918,5045111⟩
]

theorem screenA156000Block00416_00448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00416 screenA156000Boundary00448 screenA156000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 416 screenA156000Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00448_00480 : List CellEndpoint := [
  ⟨4829030,5044256⟩,
  ⟨4828144,5043404⟩,
  ⟨4827259,5042552⟩,
  ⟨4826377,5041703⟩,
  ⟨4825496,5040856⟩,
  ⟨4824617,5040010⟩,
  ⟨4823740,5039166⟩,
  ⟨4822865,5038323⟩,
  ⟨4821991,5037483⟩,
  ⟨4821119,5036644⟩,
  ⟨4820249,5035807⟩,
  ⟨4819381,5034971⟩,
  ⟨4818514,5034137⟩,
  ⟨4817649,5033305⟩,
  ⟨4816786,5032475⟩,
  ⟨4815924,5031646⟩,
  ⟨4815065,5030819⟩,
  ⟨4814207,5029993⟩,
  ⟨4813350,5029169⟩,
  ⟨4812496,5028347⟩,
  ⟨4811643,5027527⟩,
  ⟨4810792,5026708⟩,
  ⟨4809942,5025890⟩,
  ⟨4809094,5025075⟩,
  ⟨4808248,5024260⟩,
  ⟨4807403,5023448⟩,
  ⟨4806560,5022637⟩,
  ⟨4805719,5021828⟩,
  ⟨4804879,5021020⟩,
  ⟨4804041,5020214⟩,
  ⟨4803204,5019409⟩,
  ⟨4802370,5018606⟩
]

theorem screenA156000Block00448_00480 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00448 screenA156000Boundary00480 screenA156000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 448 screenA156000Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00480_00512 : List CellEndpoint := [
  ⟨4801536,5017805⟩,
  ⟨4800705,5017005⟩,
  ⟨4799874,5016206⟩,
  ⟨4799046,5015410⟩,
  ⟨4798219,5014614⟩,
  ⟨4797394,5013820⟩,
  ⟨4796570,5013028⟩,
  ⟨4795748,5012237⟩,
  ⟨4794927,5011448⟩,
  ⟨4794108,5010660⟩,
  ⟨4793290,5009874⟩,
  ⟨4792474,5009089⟩,
  ⟨4791660,5008306⟩,
  ⟨4790847,5007524⟩,
  ⟨4790035,5006744⟩,
  ⟨4789225,5005965⟩,
  ⟨4788417,5005187⟩,
  ⟨4787610,5004411⟩,
  ⟨4786804,5003637⟩,
  ⟨4786000,5002864⟩,
  ⟨4785198,5002092⟩,
  ⟨4784397,5001322⟩,
  ⟨4783597,5000553⟩,
  ⟨4782799,4999786⟩,
  ⟨4782002,4999020⟩,
  ⟨4781207,4998255⟩,
  ⟨4780414,4997492⟩,
  ⟨4779621,4996730⟩,
  ⟨4778830,4995970⟩,
  ⟨4778041,4995211⟩,
  ⟨4777253,4994454⟩,
  ⟨4776466,4993697⟩
]

theorem screenA156000Block00480_00512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00480 screenA156000Boundary00512 screenA156000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 480 screenA156000Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00000_00064 : List CellEndpoint := screenA156000Rows00000_00032++screenA156000Rows00032_00064
theorem screenA156000Block00000_00064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary00064 screenA156000Rows00000_00064 :=
  screenA156000Block00000_00032.append screenA156000Block00032_00064

def screenA156000Rows00064_00128 : List CellEndpoint := screenA156000Rows00064_00096++screenA156000Rows00096_00128
theorem screenA156000Block00064_00128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00064 screenA156000Boundary00128 screenA156000Rows00064_00128 :=
  screenA156000Block00064_00096.append screenA156000Block00096_00128

def screenA156000Rows00000_00128 : List CellEndpoint := screenA156000Rows00000_00064++screenA156000Rows00064_00128
theorem screenA156000Block00000_00128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary00128 screenA156000Rows00000_00128 :=
  screenA156000Block00000_00064.append screenA156000Block00064_00128

def screenA156000Rows00128_00192 : List CellEndpoint := screenA156000Rows00128_00160++screenA156000Rows00160_00192
theorem screenA156000Block00128_00192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00128 screenA156000Boundary00192 screenA156000Rows00128_00192 :=
  screenA156000Block00128_00160.append screenA156000Block00160_00192

def screenA156000Rows00192_00256 : List CellEndpoint := screenA156000Rows00192_00224++screenA156000Rows00224_00256
theorem screenA156000Block00192_00256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00192 screenA156000Boundary00256 screenA156000Rows00192_00256 :=
  screenA156000Block00192_00224.append screenA156000Block00224_00256

def screenA156000Rows00128_00256 : List CellEndpoint := screenA156000Rows00128_00192++screenA156000Rows00192_00256
theorem screenA156000Block00128_00256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00128 screenA156000Boundary00256 screenA156000Rows00128_00256 :=
  screenA156000Block00128_00192.append screenA156000Block00192_00256

def screenA156000Rows00000_00256 : List CellEndpoint := screenA156000Rows00000_00128++screenA156000Rows00128_00256
theorem screenA156000Block00000_00256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary00256 screenA156000Rows00000_00256 :=
  screenA156000Block00000_00128.append screenA156000Block00128_00256

def screenA156000Rows00256_00320 : List CellEndpoint := screenA156000Rows00256_00288++screenA156000Rows00288_00320
theorem screenA156000Block00256_00320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00256 screenA156000Boundary00320 screenA156000Rows00256_00320 :=
  screenA156000Block00256_00288.append screenA156000Block00288_00320

def screenA156000Rows00320_00384 : List CellEndpoint := screenA156000Rows00320_00352++screenA156000Rows00352_00384
theorem screenA156000Block00320_00384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00320 screenA156000Boundary00384 screenA156000Rows00320_00384 :=
  screenA156000Block00320_00352.append screenA156000Block00352_00384

def screenA156000Rows00256_00384 : List CellEndpoint := screenA156000Rows00256_00320++screenA156000Rows00320_00384
theorem screenA156000Block00256_00384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00256 screenA156000Boundary00384 screenA156000Rows00256_00384 :=
  screenA156000Block00256_00320.append screenA156000Block00320_00384

def screenA156000Rows00384_00448 : List CellEndpoint := screenA156000Rows00384_00416++screenA156000Rows00416_00448
theorem screenA156000Block00384_00448 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00384 screenA156000Boundary00448 screenA156000Rows00384_00448 :=
  screenA156000Block00384_00416.append screenA156000Block00416_00448

def screenA156000Rows00448_00512 : List CellEndpoint := screenA156000Rows00448_00480++screenA156000Rows00480_00512
theorem screenA156000Block00448_00512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00448 screenA156000Boundary00512 screenA156000Rows00448_00512 :=
  screenA156000Block00448_00480.append screenA156000Block00480_00512

def screenA156000Rows00384_00512 : List CellEndpoint := screenA156000Rows00384_00448++screenA156000Rows00448_00512
theorem screenA156000Block00384_00512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00384 screenA156000Boundary00512 screenA156000Rows00384_00512 :=
  screenA156000Block00384_00448.append screenA156000Block00448_00512

def screenA156000Rows00256_00512 : List CellEndpoint := screenA156000Rows00256_00384++screenA156000Rows00384_00512
theorem screenA156000Block00256_00512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00256 screenA156000Boundary00512 screenA156000Rows00256_00512 :=
  screenA156000Block00256_00384.append screenA156000Block00384_00512

def screenA156000Rows00000_00512 : List CellEndpoint := screenA156000Rows00000_00256++screenA156000Rows00256_00512
theorem screenA156000Block00000_00512 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary00512 screenA156000Rows00000_00512 :=
  screenA156000Block00000_00256.append screenA156000Block00256_00512

end V8.RealModel.ScreenGrid
