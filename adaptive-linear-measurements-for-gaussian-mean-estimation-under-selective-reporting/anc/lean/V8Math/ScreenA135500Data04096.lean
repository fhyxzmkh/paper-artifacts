import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows04096_04128 : List CellEndpoint := [
  ⟨3820320,4083295⟩,
  ⟨3820199,4083182⟩,
  ⟨3820079,4083069⟩,
  ⟨3819958,4082955⟩,
  ⟨3819838,4082842⟩,
  ⟨3819718,4082729⟩,
  ⟨3819598,4082615⟩,
  ⟨3819477,4082502⟩,
  ⟨3819357,4082389⟩,
  ⟨3819237,4082276⟩,
  ⟨3819117,4082162⟩,
  ⟨3818997,4082049⟩,
  ⟨3818876,4081936⟩,
  ⟨3818756,4081823⟩,
  ⟨3818636,4081710⟩,
  ⟨3818516,4081597⟩,
  ⟨3818396,4081484⟩,
  ⟨3818276,4081371⟩,
  ⟨3818156,4081258⟩,
  ⟨3818036,4081145⟩,
  ⟨3817916,4081032⟩,
  ⟨3817797,4080919⟩,
  ⟨3817677,4080806⟩,
  ⟨3817557,4080693⟩,
  ⟨3817437,4080580⟩,
  ⟨3817317,4080468⟩,
  ⟨3817197,4080355⟩,
  ⟨3817078,4080242⟩,
  ⟨3816958,4080129⟩,
  ⟨3816838,4080017⟩,
  ⟨3816719,4079904⟩,
  ⟨3816599,4079791⟩
]

theorem screenA135500Block04096_04128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary04128 screenA135500Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4096 screenA135500Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04128_04160 : List CellEndpoint := [
  ⟨3816479,4079679⟩,
  ⟨3816360,4079566⟩,
  ⟨3816240,4079453⟩,
  ⟨3816121,4079341⟩,
  ⟨3816001,4079228⟩,
  ⟨3815882,4079116⟩,
  ⟨3815762,4079003⟩,
  ⟨3815643,4078891⟩,
  ⟨3815523,4078778⟩,
  ⟨3815404,4078666⟩,
  ⟨3815285,4078553⟩,
  ⟨3815165,4078441⟩,
  ⟨3815046,4078329⟩,
  ⟨3814927,4078216⟩,
  ⟨3814808,4078104⟩,
  ⟨3814688,4077992⟩,
  ⟨3814569,4077880⟩,
  ⟨3814450,4077767⟩,
  ⟨3814331,4077655⟩,
  ⟨3814212,4077543⟩,
  ⟨3814093,4077431⟩,
  ⟨3813973,4077319⟩,
  ⟨3813854,4077207⟩,
  ⟨3813735,4077095⟩,
  ⟨3813616,4076982⟩,
  ⟨3813497,4076870⟩,
  ⟨3813378,4076758⟩,
  ⟨3813260,4076646⟩,
  ⟨3813141,4076534⟩,
  ⟨3813022,4076423⟩,
  ⟨3812903,4076311⟩,
  ⟨3812784,4076199⟩
]

theorem screenA135500Block04128_04160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04128 screenA135500Boundary04160 screenA135500Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4128 screenA135500Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04160_04192 : List CellEndpoint := [
  ⟨3812665,4076087⟩,
  ⟨3812547,4075975⟩,
  ⟨3812428,4075863⟩,
  ⟨3812309,4075751⟩,
  ⟨3812190,4075640⟩,
  ⟨3812072,4075528⟩,
  ⟨3811953,4075416⟩,
  ⟨3811834,4075304⟩,
  ⟨3811716,4075193⟩,
  ⟨3811597,4075081⟩,
  ⟨3811479,4074970⟩,
  ⟨3811360,4074858⟩,
  ⟨3811242,4074746⟩,
  ⟨3811123,4074635⟩,
  ⟨3811005,4074523⟩,
  ⟨3810886,4074412⟩,
  ⟨3810768,4074300⟩,
  ⟨3810650,4074189⟩,
  ⟨3810531,4074077⟩,
  ⟨3810413,4073966⟩,
  ⟨3810295,4073855⟩,
  ⟨3810176,4073743⟩,
  ⟨3810058,4073632⟩,
  ⟨3809940,4073521⟩,
  ⟨3809822,4073409⟩,
  ⟨3809704,4073298⟩,
  ⟨3809585,4073187⟩,
  ⟨3809467,4073076⟩,
  ⟨3809349,4072964⟩,
  ⟨3809231,4072853⟩,
  ⟨3809113,4072742⟩,
  ⟨3808995,4072631⟩
]

theorem screenA135500Block04160_04192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04160 screenA135500Boundary04192 screenA135500Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4160 screenA135500Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04192_04224 : List CellEndpoint := [
  ⟨3808877,4072520⟩,
  ⟨3808759,4072409⟩,
  ⟨3808641,4072298⟩,
  ⟨3808523,4072187⟩,
  ⟨3808405,4072076⟩,
  ⟨3808287,4071965⟩,
  ⟨3808170,4071854⟩,
  ⟨3808052,4071743⟩,
  ⟨3807934,4071632⟩,
  ⟨3807816,4071521⟩,
  ⟨3807698,4071410⟩,
  ⟨3807581,4071299⟩,
  ⟨3807463,4071188⟩,
  ⟨3807345,4071078⟩,
  ⟨3807228,4070967⟩,
  ⟨3807110,4070856⟩,
  ⟨3806992,4070745⟩,
  ⟨3806875,4070635⟩,
  ⟨3806757,4070524⟩,
  ⟨3806640,4070413⟩,
  ⟨3806522,4070303⟩,
  ⟨3806405,4070192⟩,
  ⟨3806287,4070082⟩,
  ⟨3806170,4069971⟩,
  ⟨3806053,4069861⟩,
  ⟨3805935,4069750⟩,
  ⟨3805818,4069640⟩,
  ⟨3805700,4069529⟩,
  ⟨3805583,4069419⟩,
  ⟨3805466,4069308⟩,
  ⟨3805349,4069198⟩,
  ⟨3805231,4069087⟩
]

theorem screenA135500Block04192_04224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04192 screenA135500Boundary04224 screenA135500Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4192 screenA135500Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04224_04256 : List CellEndpoint := [
  ⟨3805114,4068977⟩,
  ⟨3804997,4068867⟩,
  ⟨3804880,4068756⟩,
  ⟨3804763,4068646⟩,
  ⟨3804646,4068536⟩,
  ⟨3804529,4068426⟩,
  ⟨3804411,4068316⟩,
  ⟨3804294,4068205⟩,
  ⟨3804177,4068095⟩,
  ⟨3804060,4067985⟩,
  ⟨3803943,4067875⟩,
  ⟨3803827,4067765⟩,
  ⟨3803710,4067655⟩,
  ⟨3803593,4067545⟩,
  ⟨3803476,4067435⟩,
  ⟨3803359,4067325⟩,
  ⟨3803242,4067215⟩,
  ⟨3803125,4067105⟩,
  ⟨3803009,4066995⟩,
  ⟨3802892,4066885⟩,
  ⟨3802775,4066775⟩,
  ⟨3802658,4066665⟩,
  ⟨3802542,4066555⟩,
  ⟨3802425,4066446⟩,
  ⟨3802309,4066336⟩,
  ⟨3802192,4066226⟩,
  ⟨3802075,4066116⟩,
  ⟨3801959,4066007⟩,
  ⟨3801842,4065897⟩,
  ⟨3801726,4065787⟩,
  ⟨3801609,4065678⟩,
  ⟨3801493,4065568⟩
]

theorem screenA135500Block04224_04256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04224 screenA135500Boundary04256 screenA135500Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4224 screenA135500Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04256_04288 : List CellEndpoint := [
  ⟨3801376,4065458⟩,
  ⟨3801260,4065349⟩,
  ⟨3801144,4065239⟩,
  ⟨3801027,4065130⟩,
  ⟨3800911,4065020⟩,
  ⟨3800795,4064911⟩,
  ⟨3800678,4064801⟩,
  ⟨3800562,4064692⟩,
  ⟨3800446,4064582⟩,
  ⟨3800330,4064473⟩,
  ⟨3800213,4064364⟩,
  ⟨3800097,4064254⟩,
  ⟨3799981,4064145⟩,
  ⟨3799865,4064036⟩,
  ⟨3799749,4063926⟩,
  ⟨3799633,4063817⟩,
  ⟨3799517,4063708⟩,
  ⟨3799401,4063599⟩,
  ⟨3799285,4063489⟩,
  ⟨3799169,4063380⟩,
  ⟨3799053,4063271⟩,
  ⟨3798937,4063162⟩,
  ⟨3798821,4063053⟩,
  ⟨3798705,4062944⟩,
  ⟨3798589,4062835⟩,
  ⟨3798473,4062726⟩,
  ⟨3798358,4062617⟩,
  ⟨3798242,4062508⟩,
  ⟨3798126,4062399⟩,
  ⟨3798010,4062290⟩,
  ⟨3797895,4062181⟩,
  ⟨3797779,4062072⟩
]

theorem screenA135500Block04256_04288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04256 screenA135500Boundary04288 screenA135500Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4256 screenA135500Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04288_04320 : List CellEndpoint := [
  ⟨3797663,4061963⟩,
  ⟨3797548,4061854⟩,
  ⟨3797432,4061746⟩,
  ⟨3797316,4061637⟩,
  ⟨3797201,4061528⟩,
  ⟨3797085,4061419⟩,
  ⟨3796970,4061311⟩,
  ⟨3796854,4061202⟩,
  ⟨3796739,4061093⟩,
  ⟨3796623,4060984⟩,
  ⟨3796508,4060876⟩,
  ⟨3796393,4060767⟩,
  ⟨3796277,4060659⟩,
  ⟨3796162,4060550⟩,
  ⟨3796046,4060441⟩,
  ⟨3795931,4060333⟩,
  ⟨3795816,4060224⟩,
  ⟨3795701,4060116⟩,
  ⟨3795585,4060008⟩,
  ⟨3795470,4059899⟩,
  ⟨3795355,4059791⟩,
  ⟨3795240,4059682⟩,
  ⟨3795125,4059574⟩,
  ⟨3795010,4059466⟩,
  ⟨3794894,4059357⟩,
  ⟨3794779,4059249⟩,
  ⟨3794664,4059141⟩,
  ⟨3794549,4059032⟩,
  ⟨3794434,4058924⟩,
  ⟨3794319,4058816⟩,
  ⟨3794204,4058708⟩,
  ⟨3794089,4058600⟩
]

theorem screenA135500Block04288_04320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04288 screenA135500Boundary04320 screenA135500Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4288 screenA135500Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04320_04352 : List CellEndpoint := [
  ⟨3793974,4058491⟩,
  ⟨3793860,4058383⟩,
  ⟨3793745,4058275⟩,
  ⟨3793630,4058167⟩,
  ⟨3793515,4058059⟩,
  ⟨3793400,4057951⟩,
  ⟨3793286,4057843⟩,
  ⟨3793171,4057735⟩,
  ⟨3793056,4057627⟩,
  ⟨3792941,4057519⟩,
  ⟨3792827,4057411⟩,
  ⟨3792712,4057303⟩,
  ⟨3792597,4057195⟩,
  ⟨3792483,4057088⟩,
  ⟨3792368,4056980⟩,
  ⟨3792254,4056872⟩,
  ⟨3792139,4056764⟩,
  ⟨3792025,4056656⟩,
  ⟨3791910,4056549⟩,
  ⟨3791796,4056441⟩,
  ⟨3791681,4056333⟩,
  ⟨3791567,4056226⟩,
  ⟨3791452,4056118⟩,
  ⟨3791338,4056010⟩,
  ⟨3791224,4055903⟩,
  ⟨3791109,4055795⟩,
  ⟨3790995,4055688⟩,
  ⟨3790881,4055580⟩,
  ⟨3790766,4055472⟩,
  ⟨3790652,4055365⟩,
  ⟨3790538,4055257⟩,
  ⟨3790424,4055150⟩
]

theorem screenA135500Block04320_04352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04320 screenA135500Boundary04352 screenA135500Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4320 screenA135500Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04352_04384 : List CellEndpoint := [
  ⟨3790310,4055043⟩,
  ⟨3790196,4054935⟩,
  ⟨3790081,4054828⟩,
  ⟨3789967,4054720⟩,
  ⟨3789853,4054613⟩,
  ⟨3789739,4054506⟩,
  ⟨3789625,4054398⟩,
  ⟨3789511,4054291⟩,
  ⟨3789397,4054184⟩,
  ⟨3789283,4054077⟩,
  ⟨3789169,4053969⟩,
  ⟨3789055,4053862⟩,
  ⟨3788942,4053755⟩,
  ⟨3788828,4053648⟩,
  ⟨3788714,4053541⟩,
  ⟨3788600,4053434⟩,
  ⟨3788486,4053327⟩,
  ⟨3788372,4053220⟩,
  ⟨3788259,4053113⟩,
  ⟨3788145,4053006⟩,
  ⟨3788031,4052899⟩,
  ⟨3787918,4052792⟩,
  ⟨3787804,4052685⟩,
  ⟨3787690,4052578⟩,
  ⟨3787577,4052471⟩,
  ⟨3787463,4052364⟩,
  ⟨3787349,4052257⟩,
  ⟨3787236,4052150⟩,
  ⟨3787122,4052043⟩,
  ⟨3787009,4051937⟩,
  ⟨3786895,4051830⟩,
  ⟨3786782,4051723⟩
]

theorem screenA135500Block04352_04384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04352 screenA135500Boundary04384 screenA135500Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4352 screenA135500Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04384_04416 : List CellEndpoint := [
  ⟨3786669,4051616⟩,
  ⟨3786555,4051510⟩,
  ⟨3786442,4051403⟩,
  ⟨3786328,4051296⟩,
  ⟨3786215,4051190⟩,
  ⟨3786102,4051083⟩,
  ⟨3785988,4050976⟩,
  ⟨3785875,4050870⟩,
  ⟨3785762,4050763⟩,
  ⟨3785649,4050657⟩,
  ⟨3785535,4050550⟩,
  ⟨3785422,4050444⟩,
  ⟨3785309,4050337⟩,
  ⟨3785196,4050231⟩,
  ⟨3785083,4050124⟩,
  ⟨3784970,4050018⟩,
  ⟨3784857,4049912⟩,
  ⟨3784744,4049805⟩,
  ⟨3784631,4049699⟩,
  ⟨3784518,4049593⟩,
  ⟨3784405,4049486⟩,
  ⟨3784292,4049380⟩,
  ⟨3784179,4049274⟩,
  ⟨3784066,4049168⟩,
  ⟨3783953,4049061⟩,
  ⟨3783840,4048955⟩,
  ⟨3783727,4048849⟩,
  ⟨3783614,4048743⟩,
  ⟨3783502,4048637⟩,
  ⟨3783389,4048531⟩,
  ⟨3783276,4048425⟩,
  ⟨3783163,4048319⟩
]

theorem screenA135500Block04384_04416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04384 screenA135500Boundary04416 screenA135500Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4384 screenA135500Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04416_04448 : List CellEndpoint := [
  ⟨3783051,4048212⟩,
  ⟨3782938,4048106⟩,
  ⟨3782825,4048000⟩,
  ⟨3782713,4047895⟩,
  ⟨3782600,4047789⟩,
  ⟨3782488,4047683⟩,
  ⟨3782375,4047577⟩,
  ⟨3782262,4047471⟩,
  ⟨3782150,4047365⟩,
  ⟨3782037,4047259⟩,
  ⟨3781925,4047153⟩,
  ⟨3781812,4047048⟩,
  ⟨3781700,4046942⟩,
  ⟨3781588,4046836⟩,
  ⟨3781475,4046730⟩,
  ⟨3781363,4046625⟩,
  ⟨3781250,4046519⟩,
  ⟨3781138,4046413⟩,
  ⟨3781026,4046308⟩,
  ⟨3780914,4046202⟩,
  ⟨3780801,4046096⟩,
  ⟨3780689,4045991⟩,
  ⟨3780577,4045885⟩,
  ⟨3780465,4045780⟩,
  ⟨3780352,4045674⟩,
  ⟨3780240,4045569⟩,
  ⟨3780128,4045463⟩,
  ⟨3780016,4045358⟩,
  ⟨3779904,4045252⟩,
  ⟨3779792,4045147⟩,
  ⟨3779680,4045041⟩,
  ⟨3779568,4044936⟩
]

theorem screenA135500Block04416_04448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04416 screenA135500Boundary04448 screenA135500Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4416 screenA135500Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04448_04480 : List CellEndpoint := [
  ⟨3779456,4044831⟩,
  ⟨3779344,4044725⟩,
  ⟨3779232,4044620⟩,
  ⟨3779120,4044515⟩,
  ⟨3779008,4044409⟩,
  ⟨3778896,4044304⟩,
  ⟨3778784,4044199⟩,
  ⟨3778673,4044094⟩,
  ⟨3778561,4043989⟩,
  ⟨3778449,4043883⟩,
  ⟨3778337,4043778⟩,
  ⟨3778225,4043673⟩,
  ⟨3778114,4043568⟩,
  ⟨3778002,4043463⟩,
  ⟨3777890,4043358⟩,
  ⟨3777779,4043253⟩,
  ⟨3777667,4043148⟩,
  ⟨3777555,4043043⟩,
  ⟨3777444,4042938⟩,
  ⟨3777332,4042833⟩,
  ⟨3777221,4042728⟩,
  ⟨3777109,4042623⟩,
  ⟨3776998,4042518⟩,
  ⟨3776886,4042413⟩,
  ⟨3776775,4042308⟩,
  ⟨3776663,4042204⟩,
  ⟨3776552,4042099⟩,
  ⟨3776440,4041994⟩,
  ⟨3776329,4041889⟩,
  ⟨3776218,4041785⟩,
  ⟨3776106,4041680⟩,
  ⟨3775995,4041575⟩
]

theorem screenA135500Block04448_04480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04448 screenA135500Boundary04480 screenA135500Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4448 screenA135500Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04480_04512 : List CellEndpoint := [
  ⟨3775884,4041470⟩,
  ⟨3775772,4041366⟩,
  ⟨3775661,4041261⟩,
  ⟨3775550,4041157⟩,
  ⟨3775439,4041052⟩,
  ⟨3775328,4040947⟩,
  ⟨3775216,4040843⟩,
  ⟨3775105,4040738⟩,
  ⟨3774994,4040634⟩,
  ⟨3774883,4040529⟩,
  ⟨3774772,4040425⟩,
  ⟨3774661,4040320⟩,
  ⟨3774550,4040216⟩,
  ⟨3774439,4040112⟩,
  ⟨3774328,4040007⟩,
  ⟨3774217,4039903⟩,
  ⟨3774106,4039798⟩,
  ⟨3773995,4039694⟩,
  ⟨3773884,4039590⟩,
  ⟨3773773,4039486⟩,
  ⟨3773663,4039381⟩,
  ⟨3773552,4039277⟩,
  ⟨3773441,4039173⟩,
  ⟨3773330,4039069⟩,
  ⟨3773219,4038964⟩,
  ⟨3773109,4038860⟩,
  ⟨3772998,4038756⟩,
  ⟨3772887,4038652⟩,
  ⟨3772776,4038548⟩,
  ⟨3772666,4038444⟩,
  ⟨3772555,4038340⟩,
  ⟨3772445,4038236⟩
]

theorem screenA135500Block04480_04512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04480 screenA135500Boundary04512 screenA135500Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4480 screenA135500Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04512_04544 : List CellEndpoint := [
  ⟨3772334,4038132⟩,
  ⟨3772223,4038028⟩,
  ⟨3772113,4037924⟩,
  ⟨3772002,4037820⟩,
  ⟨3771892,4037716⟩,
  ⟨3771781,4037612⟩,
  ⟨3771671,4037508⟩,
  ⟨3771560,4037404⟩,
  ⟨3771450,4037300⟩,
  ⟨3771340,4037197⟩,
  ⟨3771229,4037093⟩,
  ⟨3771119,4036989⟩,
  ⟨3771008,4036885⟩,
  ⟨3770898,4036781⟩,
  ⟨3770788,4036678⟩,
  ⟨3770678,4036574⟩,
  ⟨3770567,4036470⟩,
  ⟨3770457,4036367⟩,
  ⟨3770347,4036263⟩,
  ⟨3770237,4036159⟩,
  ⟨3770127,4036056⟩,
  ⟨3770016,4035952⟩,
  ⟨3769906,4035849⟩,
  ⟨3769796,4035745⟩,
  ⟨3769686,4035642⟩,
  ⟨3769576,4035538⟩,
  ⟨3769466,4035435⟩,
  ⟨3769356,4035331⟩,
  ⟨3769246,4035228⟩,
  ⟨3769136,4035124⟩,
  ⟨3769026,4035021⟩,
  ⟨3768916,4034917⟩
]

theorem screenA135500Block04512_04544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04512 screenA135500Boundary04544 screenA135500Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4512 screenA135500Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04544_04576 : List CellEndpoint := [
  ⟨3768806,4034814⟩,
  ⟨3768696,4034711⟩,
  ⟨3768586,4034607⟩,
  ⟨3768477,4034504⟩,
  ⟨3768367,4034401⟩,
  ⟨3768257,4034298⟩,
  ⟨3768147,4034194⟩,
  ⟨3768037,4034091⟩,
  ⟨3767928,4033988⟩,
  ⟨3767818,4033885⟩,
  ⟨3767708,4033782⟩,
  ⟨3767599,4033679⟩,
  ⟨3767489,4033575⟩,
  ⟨3767379,4033472⟩,
  ⟨3767270,4033369⟩,
  ⟨3767160,4033266⟩,
  ⟨3767050,4033163⟩,
  ⟨3766941,4033060⟩,
  ⟨3766831,4032957⟩,
  ⟨3766722,4032854⟩,
  ⟨3766612,4032751⟩,
  ⟨3766503,4032648⟩,
  ⟨3766393,4032545⟩,
  ⟨3766284,4032442⟩,
  ⟨3766175,4032340⟩,
  ⟨3766065,4032237⟩,
  ⟨3765956,4032134⟩,
  ⟨3765847,4032031⟩,
  ⟨3765737,4031928⟩,
  ⟨3765628,4031826⟩,
  ⟨3765519,4031723⟩,
  ⟨3765409,4031620⟩
]

theorem screenA135500Block04544_04576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04544 screenA135500Boundary04576 screenA135500Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4544 screenA135500Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04576_04608 : List CellEndpoint := [
  ⟨3765300,4031517⟩,
  ⟨3765191,4031415⟩,
  ⟨3765082,4031312⟩,
  ⟨3764973,4031209⟩,
  ⟨3764863,4031107⟩,
  ⟨3764754,4031004⟩,
  ⟨3764645,4030901⟩,
  ⟨3764536,4030799⟩,
  ⟨3764427,4030696⟩,
  ⟨3764318,4030594⟩,
  ⟨3764209,4030491⟩,
  ⟨3764100,4030389⟩,
  ⟨3763991,4030286⟩,
  ⟨3763882,4030184⟩,
  ⟨3763773,4030081⟩,
  ⟨3763664,4029979⟩,
  ⟨3763555,4029877⟩,
  ⟨3763446,4029774⟩,
  ⟨3763338,4029672⟩,
  ⟨3763229,4029570⟩,
  ⟨3763120,4029467⟩,
  ⟨3763011,4029365⟩,
  ⟨3762902,4029263⟩,
  ⟨3762794,4029160⟩,
  ⟨3762685,4029058⟩,
  ⟨3762576,4028956⟩,
  ⟨3762467,4028854⟩,
  ⟨3762359,4028752⟩,
  ⟨3762250,4028650⟩,
  ⟨3762141,4028547⟩,
  ⟨3762033,4028445⟩,
  ⟨3761924,4028343⟩
]

theorem screenA135500Block04576_04608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04576 screenA135500Boundary04608 screenA135500Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4576 screenA135500Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04096_04160 : List CellEndpoint := screenA135500Rows04096_04128++screenA135500Rows04128_04160
theorem screenA135500Block04096_04160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary04160 screenA135500Rows04096_04160 :=
  screenA135500Block04096_04128.append screenA135500Block04128_04160

def screenA135500Rows04160_04224 : List CellEndpoint := screenA135500Rows04160_04192++screenA135500Rows04192_04224
theorem screenA135500Block04160_04224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04160 screenA135500Boundary04224 screenA135500Rows04160_04224 :=
  screenA135500Block04160_04192.append screenA135500Block04192_04224

def screenA135500Rows04096_04224 : List CellEndpoint := screenA135500Rows04096_04160++screenA135500Rows04160_04224
theorem screenA135500Block04096_04224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary04224 screenA135500Rows04096_04224 :=
  screenA135500Block04096_04160.append screenA135500Block04160_04224

def screenA135500Rows04224_04288 : List CellEndpoint := screenA135500Rows04224_04256++screenA135500Rows04256_04288
theorem screenA135500Block04224_04288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04224 screenA135500Boundary04288 screenA135500Rows04224_04288 :=
  screenA135500Block04224_04256.append screenA135500Block04256_04288

def screenA135500Rows04288_04352 : List CellEndpoint := screenA135500Rows04288_04320++screenA135500Rows04320_04352
theorem screenA135500Block04288_04352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04288 screenA135500Boundary04352 screenA135500Rows04288_04352 :=
  screenA135500Block04288_04320.append screenA135500Block04320_04352

def screenA135500Rows04224_04352 : List CellEndpoint := screenA135500Rows04224_04288++screenA135500Rows04288_04352
theorem screenA135500Block04224_04352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04224 screenA135500Boundary04352 screenA135500Rows04224_04352 :=
  screenA135500Block04224_04288.append screenA135500Block04288_04352

def screenA135500Rows04096_04352 : List CellEndpoint := screenA135500Rows04096_04224++screenA135500Rows04224_04352
theorem screenA135500Block04096_04352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary04352 screenA135500Rows04096_04352 :=
  screenA135500Block04096_04224.append screenA135500Block04224_04352

def screenA135500Rows04352_04416 : List CellEndpoint := screenA135500Rows04352_04384++screenA135500Rows04384_04416
theorem screenA135500Block04352_04416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04352 screenA135500Boundary04416 screenA135500Rows04352_04416 :=
  screenA135500Block04352_04384.append screenA135500Block04384_04416

def screenA135500Rows04416_04480 : List CellEndpoint := screenA135500Rows04416_04448++screenA135500Rows04448_04480
theorem screenA135500Block04416_04480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04416 screenA135500Boundary04480 screenA135500Rows04416_04480 :=
  screenA135500Block04416_04448.append screenA135500Block04448_04480

def screenA135500Rows04352_04480 : List CellEndpoint := screenA135500Rows04352_04416++screenA135500Rows04416_04480
theorem screenA135500Block04352_04480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04352 screenA135500Boundary04480 screenA135500Rows04352_04480 :=
  screenA135500Block04352_04416.append screenA135500Block04416_04480

def screenA135500Rows04480_04544 : List CellEndpoint := screenA135500Rows04480_04512++screenA135500Rows04512_04544
theorem screenA135500Block04480_04544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04480 screenA135500Boundary04544 screenA135500Rows04480_04544 :=
  screenA135500Block04480_04512.append screenA135500Block04512_04544

def screenA135500Rows04544_04608 : List CellEndpoint := screenA135500Rows04544_04576++screenA135500Rows04576_04608
theorem screenA135500Block04544_04608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04544 screenA135500Boundary04608 screenA135500Rows04544_04608 :=
  screenA135500Block04544_04576.append screenA135500Block04576_04608

def screenA135500Rows04480_04608 : List CellEndpoint := screenA135500Rows04480_04544++screenA135500Rows04544_04608
theorem screenA135500Block04480_04608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04480 screenA135500Boundary04608 screenA135500Rows04480_04608 :=
  screenA135500Block04480_04544.append screenA135500Block04544_04608

def screenA135500Rows04352_04608 : List CellEndpoint := screenA135500Rows04352_04480++screenA135500Rows04480_04608
theorem screenA135500Block04352_04608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04352 screenA135500Boundary04608 screenA135500Rows04352_04608 :=
  screenA135500Block04352_04480.append screenA135500Block04480_04608

def screenA135500Rows04096_04608 : List CellEndpoint := screenA135500Rows04096_04352++screenA135500Rows04352_04608
theorem screenA135500Block04096_04608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary04608 screenA135500Rows04096_04608 :=
  screenA135500Block04096_04352.append screenA135500Block04352_04608

end V8.RealModel.ScreenGrid
