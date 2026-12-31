import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows03072_03104 : List CellEndpoint := [
  ⟨4010087,4262464⟩,
  ⟨4009933,4262318⟩,
  ⟨4009779,4262173⟩,
  ⟨4009626,4262027⟩,
  ⟨4009472,4261882⟩,
  ⟨4009319,4261737⟩,
  ⟨4009165,4261592⟩,
  ⟨4009012,4261447⟩,
  ⟨4008859,4261301⟩,
  ⟨4008705,4261156⟩,
  ⟨4008552,4261011⟩,
  ⟨4008399,4260866⟩,
  ⟨4008246,4260721⟩,
  ⟨4008093,4260576⟩,
  ⟨4007939,4260432⟩,
  ⟨4007786,4260287⟩,
  ⟨4007633,4260142⟩,
  ⟨4007481,4259997⟩,
  ⟨4007328,4259853⟩,
  ⟨4007175,4259708⟩,
  ⟨4007022,4259563⟩,
  ⟨4006869,4259419⟩,
  ⟨4006716,4259274⟩,
  ⟨4006564,4259130⟩,
  ⟨4006411,4258985⟩,
  ⟨4006259,4258841⟩,
  ⟨4006106,4258697⟩,
  ⟨4005954,4258552⟩,
  ⟨4005801,4258408⟩,
  ⟨4005649,4258264⟩,
  ⟨4005496,4258120⟩,
  ⟨4005344,4257975⟩
]

theorem screenA165100Block03072_03104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03072 screenA165100Boundary03104 screenA165100Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3072 screenA165100Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03104_03136 : List CellEndpoint := [
  ⟨4005192,4257831⟩,
  ⟨4005039,4257687⟩,
  ⟨4004887,4257543⟩,
  ⟨4004735,4257399⟩,
  ⟨4004583,4257255⟩,
  ⟨4004431,4257111⟩,
  ⟨4004279,4256968⟩,
  ⟨4004127,4256824⟩,
  ⟨4003975,4256680⟩,
  ⟨4003823,4256536⟩,
  ⟨4003671,4256393⟩,
  ⟨4003519,4256249⟩,
  ⟨4003368,4256105⟩,
  ⟨4003216,4255962⟩,
  ⟨4003064,4255818⟩,
  ⟨4002913,4255675⟩,
  ⟨4002761,4255531⟩,
  ⟨4002610,4255388⟩,
  ⟨4002458,4255245⟩,
  ⟨4002307,4255101⟩,
  ⟨4002155,4254958⟩,
  ⟨4002004,4254815⟩,
  ⟨4001853,4254672⟩,
  ⟨4001701,4254528⟩,
  ⟨4001550,4254385⟩,
  ⟨4001399,4254242⟩,
  ⟨4001248,4254099⟩,
  ⟨4001097,4253956⟩,
  ⟨4000946,4253813⟩,
  ⟨4000795,4253670⟩,
  ⟨4000644,4253528⟩,
  ⟨4000493,4253385⟩
]

theorem screenA165100Block03104_03136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03104 screenA165100Boundary03136 screenA165100Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3104 screenA165100Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03136_03168 : List CellEndpoint := [
  ⟨4000342,4253242⟩,
  ⟨4000191,4253099⟩,
  ⟨4000040,4252957⟩,
  ⟨3999889,4252814⟩,
  ⟨3999739,4252671⟩,
  ⟨3999588,4252529⟩,
  ⟨3999437,4252386⟩,
  ⟨3999287,4252244⟩,
  ⟨3999136,4252101⟩,
  ⟨3998986,4251959⟩,
  ⟨3998835,4251817⟩,
  ⟨3998685,4251674⟩,
  ⟨3998534,4251532⟩,
  ⟨3998384,4251390⟩,
  ⟨3998234,4251248⟩,
  ⟨3998083,4251105⟩,
  ⟨3997933,4250963⟩,
  ⟨3997783,4250821⟩,
  ⟨3997633,4250679⟩,
  ⟨3997483,4250537⟩,
  ⟨3997333,4250395⟩,
  ⟨3997183,4250253⟩,
  ⟨3997033,4250111⟩,
  ⟨3996883,4249970⟩,
  ⟨3996733,4249828⟩,
  ⟨3996583,4249686⟩,
  ⟨3996434,4249544⟩,
  ⟨3996284,4249403⟩,
  ⟨3996134,4249261⟩,
  ⟨3995984,4249119⟩,
  ⟨3995835,4248978⟩,
  ⟨3995685,4248836⟩
]

theorem screenA165100Block03136_03168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03136 screenA165100Boundary03168 screenA165100Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3136 screenA165100Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03168_03200 : List CellEndpoint := [
  ⟨3995536,4248695⟩,
  ⟨3995386,4248553⟩,
  ⟨3995237,4248412⟩,
  ⟨3995087,4248271⟩,
  ⟨3994938,4248129⟩,
  ⟨3994789,4247988⟩,
  ⟨3994639,4247847⟩,
  ⟨3994490,4247706⟩,
  ⟨3994341,4247565⟩,
  ⟨3994192,4247423⟩,
  ⟨3994043,4247282⟩,
  ⟨3993894,4247141⟩,
  ⟨3993745,4247000⟩,
  ⟨3993596,4246859⟩,
  ⟨3993447,4246719⟩,
  ⟨3993298,4246578⟩,
  ⟨3993149,4246437⟩,
  ⟨3993000,4246296⟩,
  ⟨3992851,4246155⟩,
  ⟨3992703,4246015⟩,
  ⟨3992554,4245874⟩,
  ⟨3992405,4245733⟩,
  ⟨3992257,4245593⟩,
  ⟨3992108,4245452⟩,
  ⟨3991960,4245312⟩,
  ⟨3991811,4245171⟩,
  ⟨3991663,4245031⟩,
  ⟨3991514,4244890⟩,
  ⟨3991366,4244750⟩,
  ⟨3991218,4244610⟩,
  ⟨3991069,4244470⟩,
  ⟨3990921,4244329⟩
]

theorem screenA165100Block03168_03200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03168 screenA165100Boundary03200 screenA165100Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3168 screenA165100Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03200_03232 : List CellEndpoint := [
  ⟨3990773,4244189⟩,
  ⟨3990625,4244049⟩,
  ⟨3990477,4243909⟩,
  ⟨3990328,4243769⟩,
  ⟨3990180,4243629⟩,
  ⟨3990032,4243489⟩,
  ⟨3989885,4243349⟩,
  ⟨3989737,4243209⟩,
  ⟨3989589,4243069⟩,
  ⟨3989441,4242929⟩,
  ⟨3989293,4242789⟩,
  ⟨3989145,4242650⟩,
  ⟨3988998,4242510⟩,
  ⟨3988850,4242370⟩,
  ⟨3988702,4242231⟩,
  ⟨3988555,4242091⟩,
  ⟨3988407,4241951⟩,
  ⟨3988260,4241812⟩,
  ⟨3988112,4241672⟩,
  ⟨3987965,4241533⟩,
  ⟨3987818,4241394⟩,
  ⟨3987670,4241254⟩,
  ⟨3987523,4241115⟩,
  ⟨3987376,4240976⟩,
  ⟨3987228,4240836⟩,
  ⟨3987081,4240697⟩,
  ⟨3986934,4240558⟩,
  ⟨3986787,4240419⟩,
  ⟨3986640,4240280⟩,
  ⟨3986493,4240141⟩,
  ⟨3986346,4240002⟩,
  ⟨3986199,4239863⟩
]

theorem screenA165100Block03200_03232 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03200 screenA165100Boundary03232 screenA165100Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3200 screenA165100Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03232_03264 : List CellEndpoint := [
  ⟨3986052,4239724⟩,
  ⟨3985905,4239585⟩,
  ⟨3985759,4239446⟩,
  ⟨3985612,4239307⟩,
  ⟨3985465,4239168⟩,
  ⟨3985318,4239030⟩,
  ⟨3985172,4238891⟩,
  ⟨3985025,4238752⟩,
  ⟨3984879,4238614⟩,
  ⟨3984732,4238475⟩,
  ⟨3984586,4238337⟩,
  ⟨3984439,4238198⟩,
  ⟨3984293,4238060⟩,
  ⟨3984146,4237921⟩,
  ⟨3984000,4237783⟩,
  ⟨3983854,4237644⟩,
  ⟨3983708,4237506⟩,
  ⟨3983561,4237368⟩,
  ⟨3983415,4237230⟩,
  ⟨3983269,4237091⟩,
  ⟨3983123,4236953⟩,
  ⟨3982977,4236815⟩,
  ⟨3982831,4236677⟩,
  ⟨3982685,4236539⟩,
  ⟨3982539,4236401⟩,
  ⟨3982393,4236263⟩,
  ⟨3982247,4236125⟩,
  ⟨3982102,4235987⟩,
  ⟨3981956,4235849⟩,
  ⟨3981810,4235712⟩,
  ⟨3981664,4235574⟩,
  ⟨3981519,4235436⟩
]

theorem screenA165100Block03232_03264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03232 screenA165100Boundary03264 screenA165100Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3232 screenA165100Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03264_03296 : List CellEndpoint := [
  ⟨3981373,4235298⟩,
  ⟨3981228,4235161⟩,
  ⟨3981082,4235023⟩,
  ⟨3980937,4234885⟩,
  ⟨3980791,4234748⟩,
  ⟨3980646,4234610⟩,
  ⟨3980500,4234473⟩,
  ⟨3980355,4234335⟩,
  ⟨3980210,4234198⟩,
  ⟨3980065,4234061⟩,
  ⟨3979919,4233923⟩,
  ⟨3979774,4233786⟩,
  ⟨3979629,4233649⟩,
  ⟨3979484,4233512⟩,
  ⟨3979339,4233374⟩,
  ⟨3979194,4233237⟩,
  ⟨3979049,4233100⟩,
  ⟨3978904,4232963⟩,
  ⟨3978759,4232826⟩,
  ⟨3978614,4232689⟩,
  ⟨3978470,4232552⟩,
  ⟨3978325,4232415⟩,
  ⟨3978180,4232278⟩,
  ⟨3978035,4232142⟩,
  ⟨3977891,4232005⟩,
  ⟨3977746,4231868⟩,
  ⟨3977602,4231731⟩,
  ⟨3977457,4231595⟩,
  ⟨3977312,4231458⟩,
  ⟨3977168,4231321⟩,
  ⟨3977024,4231185⟩,
  ⟨3976879,4231048⟩
]

theorem screenA165100Block03264_03296 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03264 screenA165100Boundary03296 screenA165100Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3264 screenA165100Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03296_03328 : List CellEndpoint := [
  ⟨3976735,4230912⟩,
  ⟨3976591,4230775⟩,
  ⟨3976446,4230639⟩,
  ⟨3976302,4230503⟩,
  ⟨3976158,4230366⟩,
  ⟨3976014,4230230⟩,
  ⟨3975870,4230094⟩,
  ⟨3975726,4229957⟩,
  ⟨3975582,4229821⟩,
  ⟨3975438,4229685⟩,
  ⟨3975294,4229549⟩,
  ⟨3975150,4229413⟩,
  ⟨3975006,4229277⟩,
  ⟨3974862,4229141⟩,
  ⟨3974718,4229005⟩,
  ⟨3974575,4228869⟩,
  ⟨3974431,4228733⟩,
  ⟨3974287,4228597⟩,
  ⟨3974143,4228461⟩,
  ⟨3974000,4228326⟩,
  ⟨3973856,4228190⟩,
  ⟨3973713,4228054⟩,
  ⟨3973569,4227918⟩,
  ⟨3973426,4227783⟩,
  ⟨3973282,4227647⟩,
  ⟨3973139,4227512⟩,
  ⟨3972996,4227376⟩,
  ⟨3972852,4227241⟩,
  ⟨3972709,4227105⟩,
  ⟨3972566,4226970⟩,
  ⟨3972423,4226834⟩,
  ⟨3972280,4226699⟩
]

theorem screenA165100Block03296_03328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03296 screenA165100Boundary03328 screenA165100Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3296 screenA165100Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03328_03360 : List CellEndpoint := [
  ⟨3972137,4226564⟩,
  ⟨3971994,4226428⟩,
  ⟨3971850,4226293⟩,
  ⟨3971708,4226158⟩,
  ⟨3971565,4226023⟩,
  ⟨3971422,4225888⟩,
  ⟨3971279,4225753⟩,
  ⟨3971136,4225618⟩,
  ⟨3970993,4225483⟩,
  ⟨3970850,4225348⟩,
  ⟨3970708,4225213⟩,
  ⟨3970565,4225078⟩,
  ⟨3970422,4224943⟩,
  ⟨3970280,4224808⟩,
  ⟨3970137,4224673⟩,
  ⟨3969995,4224538⟩,
  ⟨3969852,4224404⟩,
  ⟨3969710,4224269⟩,
  ⟨3969567,4224134⟩,
  ⟨3969425,4224000⟩,
  ⟨3969283,4223865⟩,
  ⟨3969140,4223731⟩,
  ⟨3968998,4223596⟩,
  ⟨3968856,4223462⟩,
  ⟨3968714,4223327⟩,
  ⟨3968571,4223193⟩,
  ⟨3968429,4223058⟩,
  ⟨3968287,4222924⟩,
  ⟨3968145,4222790⟩,
  ⟨3968003,4222656⟩,
  ⟨3967861,4222521⟩,
  ⟨3967719,4222387⟩
]

theorem screenA165100Block03328_03360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03328 screenA165100Boundary03360 screenA165100Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3328 screenA165100Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03360_03392 : List CellEndpoint := [
  ⟨3967577,4222253⟩,
  ⟨3967436,4222119⟩,
  ⟨3967294,4221985⟩,
  ⟨3967152,4221851⟩,
  ⟨3967010,4221717⟩,
  ⟨3966869,4221583⟩,
  ⟨3966727,4221449⟩,
  ⟨3966585,4221315⟩,
  ⟨3966444,4221181⟩,
  ⟨3966302,4221047⟩,
  ⟨3966161,4220914⟩,
  ⟨3966019,4220780⟩,
  ⟨3965878,4220646⟩,
  ⟨3965736,4220512⟩,
  ⟨3965595,4220379⟩,
  ⟨3965454,4220245⟩,
  ⟨3965312,4220112⟩,
  ⟨3965171,4219978⟩,
  ⟨3965030,4219845⟩,
  ⟨3964889,4219711⟩,
  ⟨3964748,4219578⟩,
  ⟨3964607,4219444⟩,
  ⟨3964465,4219311⟩,
  ⟨3964324,4219178⟩,
  ⟨3964183,4219044⟩,
  ⟨3964043,4218911⟩,
  ⟨3963902,4218778⟩,
  ⟨3963761,4218645⟩,
  ⟨3963620,4218512⟩,
  ⟨3963479,4218378⟩,
  ⟨3963338,4218245⟩,
  ⟨3963198,4218112⟩
]

theorem screenA165100Block03360_03392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03360 screenA165100Boundary03392 screenA165100Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3360 screenA165100Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03392_03424 : List CellEndpoint := [
  ⟨3963057,4217979⟩,
  ⟨3962916,4217846⟩,
  ⟨3962776,4217713⟩,
  ⟨3962635,4217581⟩,
  ⟨3962495,4217448⟩,
  ⟨3962354,4217315⟩,
  ⟨3962214,4217182⟩,
  ⟨3962073,4217049⟩,
  ⟨3961933,4216917⟩,
  ⟨3961792,4216784⟩,
  ⟨3961652,4216651⟩,
  ⟨3961512,4216519⟩,
  ⟨3961371,4216386⟩,
  ⟨3961231,4216254⟩,
  ⟨3961091,4216121⟩,
  ⟨3960951,4215989⟩,
  ⟨3960811,4215856⟩,
  ⟨3960671,4215724⟩,
  ⟨3960531,4215591⟩,
  ⟨3960391,4215459⟩,
  ⟨3960251,4215327⟩,
  ⟨3960111,4215195⟩,
  ⟨3959971,4215062⟩,
  ⟨3959831,4214930⟩,
  ⟨3959691,4214798⟩,
  ⟨3959552,4214666⟩,
  ⟨3959412,4214534⟩,
  ⟨3959272,4214402⟩,
  ⟨3959132,4214270⟩,
  ⟨3958993,4214138⟩,
  ⟨3958853,4214006⟩,
  ⟨3958714,4213874⟩
]

theorem screenA165100Block03392_03424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03392 screenA165100Boundary03424 screenA165100Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3392 screenA165100Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03424_03456 : List CellEndpoint := [
  ⟨3958574,4213742⟩,
  ⟨3958435,4213610⟩,
  ⟨3958295,4213478⟩,
  ⟨3958156,4213347⟩,
  ⟨3958016,4213215⟩,
  ⟨3957877,4213083⟩,
  ⟨3957738,4212951⟩,
  ⟨3957599,4212820⟩,
  ⟨3957459,4212688⟩,
  ⟨3957320,4212557⟩,
  ⟨3957181,4212425⟩,
  ⟨3957042,4212294⟩,
  ⟨3956903,4212162⟩,
  ⟨3956764,4212031⟩,
  ⟨3956625,4211899⟩,
  ⟨3956486,4211768⟩,
  ⟨3956347,4211637⟩,
  ⟨3956208,4211505⟩,
  ⟨3956069,4211374⟩,
  ⟨3955930,4211243⟩,
  ⟨3955791,4211112⟩,
  ⟨3955653,4210981⟩,
  ⟨3955514,4210849⟩,
  ⟨3955375,4210718⟩,
  ⟨3955237,4210587⟩,
  ⟨3955098,4210456⟩,
  ⟨3954959,4210325⟩,
  ⟨3954821,4210194⟩,
  ⟨3954682,4210063⟩,
  ⟨3954544,4209933⟩,
  ⟨3954405,4209802⟩,
  ⟨3954267,4209671⟩
]

theorem screenA165100Block03424_03456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03424 screenA165100Boundary03456 screenA165100Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3424 screenA165100Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03456_03488 : List CellEndpoint := [
  ⟨3954129,4209540⟩,
  ⟨3953990,4209409⟩,
  ⟨3953852,4209279⟩,
  ⟨3953714,4209148⟩,
  ⟨3953575,4209017⟩,
  ⟨3953437,4208887⟩,
  ⟨3953299,4208756⟩,
  ⟨3953161,4208626⟩,
  ⟨3953023,4208495⟩,
  ⟨3952885,4208365⟩,
  ⟨3952747,4208234⟩,
  ⟨3952609,4208104⟩,
  ⟨3952471,4207973⟩,
  ⟨3952333,4207843⟩,
  ⟨3952195,4207713⟩,
  ⟨3952057,4207583⟩,
  ⟨3951920,4207452⟩,
  ⟨3951782,4207322⟩,
  ⟨3951644,4207192⟩,
  ⟨3951506,4207062⟩,
  ⟨3951369,4206932⟩,
  ⟨3951231,4206802⟩,
  ⟨3951093,4206672⟩,
  ⟨3950956,4206542⟩,
  ⟨3950818,4206412⟩,
  ⟨3950681,4206282⟩,
  ⟨3950543,4206152⟩,
  ⟨3950406,4206022⟩,
  ⟨3950269,4205892⟩,
  ⟨3950131,4205762⟩,
  ⟨3949994,4205633⟩,
  ⟨3949857,4205503⟩
]

theorem screenA165100Block03456_03488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03456 screenA165100Boundary03488 screenA165100Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3456 screenA165100Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03488_03520 : List CellEndpoint := [
  ⟨3949720,4205373⟩,
  ⟨3949582,4205244⟩,
  ⟨3949445,4205114⟩,
  ⟨3949308,4204984⟩,
  ⟨3949171,4204855⟩,
  ⟨3949034,4204725⟩,
  ⟨3948897,4204596⟩,
  ⟨3948760,4204466⟩,
  ⟨3948623,4204337⟩,
  ⟨3948486,4204207⟩,
  ⟨3948349,4204078⟩,
  ⟨3948212,4203949⟩,
  ⟨3948075,4203819⟩,
  ⟨3947939,4203690⟩,
  ⟨3947802,4203561⟩,
  ⟨3947665,4203432⟩,
  ⟨3947528,4203303⟩,
  ⟨3947392,4203174⟩,
  ⟨3947255,4203044⟩,
  ⟨3947119,4202915⟩,
  ⟨3946982,4202786⟩,
  ⟨3946846,4202657⟩,
  ⟨3946709,4202528⟩,
  ⟨3946573,4202399⟩,
  ⟨3946436,4202271⟩,
  ⟨3946300,4202142⟩,
  ⟨3946164,4202013⟩,
  ⟨3946027,4201884⟩,
  ⟨3945891,4201755⟩,
  ⟨3945755,4201627⟩,
  ⟨3945619,4201498⟩,
  ⟨3945482,4201369⟩
]

theorem screenA165100Block03488_03520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03488 screenA165100Boundary03520 screenA165100Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3488 screenA165100Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03520_03552 : List CellEndpoint := [
  ⟨3945346,4201241⟩,
  ⟨3945210,4201112⟩,
  ⟨3945074,4200983⟩,
  ⟨3944938,4200855⟩,
  ⟨3944802,4200726⟩,
  ⟨3944666,4200598⟩,
  ⟨3944530,4200470⟩,
  ⟨3944394,4200341⟩,
  ⟨3944259,4200213⟩,
  ⟨3944123,4200084⟩,
  ⟨3943987,4199956⟩,
  ⟨3943851,4199828⟩,
  ⟨3943715,4199700⟩,
  ⟨3943580,4199571⟩,
  ⟨3943444,4199443⟩,
  ⟨3943309,4199315⟩,
  ⟨3943173,4199187⟩,
  ⟨3943037,4199059⟩,
  ⟨3942902,4198931⟩,
  ⟨3942766,4198803⟩,
  ⟨3942631,4198675⟩,
  ⟨3942496,4198547⟩,
  ⟨3942360,4198419⟩,
  ⟨3942225,4198291⟩,
  ⟨3942090,4198163⟩,
  ⟨3941954,4198036⟩,
  ⟨3941819,4197908⟩,
  ⟨3941684,4197780⟩,
  ⟨3941549,4197652⟩,
  ⟨3941414,4197525⟩,
  ⟨3941278,4197397⟩,
  ⟨3941143,4197269⟩
]

theorem screenA165100Block03520_03552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03520 screenA165100Boundary03552 screenA165100Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3520 screenA165100Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03552_03584 : List CellEndpoint := [
  ⟨3941008,4197142⟩,
  ⟨3940873,4197014⟩,
  ⟨3940738,4196887⟩,
  ⟨3940603,4196759⟩,
  ⟨3940469,4196632⟩,
  ⟨3940334,4196504⟩,
  ⟨3940199,4196377⟩,
  ⟨3940064,4196250⟩,
  ⟨3939929,4196122⟩,
  ⟨3939795,4195995⟩,
  ⟨3939660,4195868⟩,
  ⟨3939525,4195741⟩,
  ⟨3939391,4195613⟩,
  ⟨3939256,4195486⟩,
  ⟨3939121,4195359⟩,
  ⟨3938987,4195232⟩,
  ⟨3938852,4195105⟩,
  ⟨3938718,4194978⟩,
  ⟨3938583,4194851⟩,
  ⟨3938449,4194724⟩,
  ⟨3938315,4194597⟩,
  ⟨3938180,4194470⟩,
  ⟨3938046,4194343⟩,
  ⟨3937912,4194216⟩,
  ⟨3937778,4194090⟩,
  ⟨3937643,4193963⟩,
  ⟨3937509,4193836⟩,
  ⟨3937375,4193709⟩,
  ⟨3937241,4193583⟩,
  ⟨3937107,4193456⟩,
  ⟨3936973,4193329⟩,
  ⟨3936839,4193203⟩
]

theorem screenA165100Block03552_03584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03552 screenA165100Boundary03584 screenA165100Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3552 screenA165100Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03072_03136 : List CellEndpoint := screenA165100Rows03072_03104++screenA165100Rows03104_03136
theorem screenA165100Block03072_03136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03072 screenA165100Boundary03136 screenA165100Rows03072_03136 :=
  screenA165100Block03072_03104.append screenA165100Block03104_03136

def screenA165100Rows03136_03200 : List CellEndpoint := screenA165100Rows03136_03168++screenA165100Rows03168_03200
theorem screenA165100Block03136_03200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03136 screenA165100Boundary03200 screenA165100Rows03136_03200 :=
  screenA165100Block03136_03168.append screenA165100Block03168_03200

def screenA165100Rows03072_03200 : List CellEndpoint := screenA165100Rows03072_03136++screenA165100Rows03136_03200
theorem screenA165100Block03072_03200 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03072 screenA165100Boundary03200 screenA165100Rows03072_03200 :=
  screenA165100Block03072_03136.append screenA165100Block03136_03200

def screenA165100Rows03200_03264 : List CellEndpoint := screenA165100Rows03200_03232++screenA165100Rows03232_03264
theorem screenA165100Block03200_03264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03200 screenA165100Boundary03264 screenA165100Rows03200_03264 :=
  screenA165100Block03200_03232.append screenA165100Block03232_03264

def screenA165100Rows03264_03328 : List CellEndpoint := screenA165100Rows03264_03296++screenA165100Rows03296_03328
theorem screenA165100Block03264_03328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03264 screenA165100Boundary03328 screenA165100Rows03264_03328 :=
  screenA165100Block03264_03296.append screenA165100Block03296_03328

def screenA165100Rows03200_03328 : List CellEndpoint := screenA165100Rows03200_03264++screenA165100Rows03264_03328
theorem screenA165100Block03200_03328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03200 screenA165100Boundary03328 screenA165100Rows03200_03328 :=
  screenA165100Block03200_03264.append screenA165100Block03264_03328

def screenA165100Rows03072_03328 : List CellEndpoint := screenA165100Rows03072_03200++screenA165100Rows03200_03328
theorem screenA165100Block03072_03328 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03072 screenA165100Boundary03328 screenA165100Rows03072_03328 :=
  screenA165100Block03072_03200.append screenA165100Block03200_03328

def screenA165100Rows03328_03392 : List CellEndpoint := screenA165100Rows03328_03360++screenA165100Rows03360_03392
theorem screenA165100Block03328_03392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03328 screenA165100Boundary03392 screenA165100Rows03328_03392 :=
  screenA165100Block03328_03360.append screenA165100Block03360_03392

def screenA165100Rows03392_03456 : List CellEndpoint := screenA165100Rows03392_03424++screenA165100Rows03424_03456
theorem screenA165100Block03392_03456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03392 screenA165100Boundary03456 screenA165100Rows03392_03456 :=
  screenA165100Block03392_03424.append screenA165100Block03424_03456

def screenA165100Rows03328_03456 : List CellEndpoint := screenA165100Rows03328_03392++screenA165100Rows03392_03456
theorem screenA165100Block03328_03456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03328 screenA165100Boundary03456 screenA165100Rows03328_03456 :=
  screenA165100Block03328_03392.append screenA165100Block03392_03456

def screenA165100Rows03456_03520 : List CellEndpoint := screenA165100Rows03456_03488++screenA165100Rows03488_03520
theorem screenA165100Block03456_03520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03456 screenA165100Boundary03520 screenA165100Rows03456_03520 :=
  screenA165100Block03456_03488.append screenA165100Block03488_03520

def screenA165100Rows03520_03584 : List CellEndpoint := screenA165100Rows03520_03552++screenA165100Rows03552_03584
theorem screenA165100Block03520_03584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03520 screenA165100Boundary03584 screenA165100Rows03520_03584 :=
  screenA165100Block03520_03552.append screenA165100Block03552_03584

def screenA165100Rows03456_03584 : List CellEndpoint := screenA165100Rows03456_03520++screenA165100Rows03520_03584
theorem screenA165100Block03456_03584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03456 screenA165100Boundary03584 screenA165100Rows03456_03584 :=
  screenA165100Block03456_03520.append screenA165100Block03520_03584

def screenA165100Rows03328_03584 : List CellEndpoint := screenA165100Rows03328_03456++screenA165100Rows03456_03584
theorem screenA165100Block03328_03584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03328 screenA165100Boundary03584 screenA165100Rows03328_03584 :=
  screenA165100Block03328_03456.append screenA165100Block03456_03584

def screenA165100Rows03072_03584 : List CellEndpoint := screenA165100Rows03072_03328++screenA165100Rows03328_03584
theorem screenA165100Block03072_03584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03072 screenA165100Boundary03584 screenA165100Rows03072_03584 :=
  screenA165100Block03072_03328.append screenA165100Block03328_03584

end V8.RealModel.ScreenGrid
