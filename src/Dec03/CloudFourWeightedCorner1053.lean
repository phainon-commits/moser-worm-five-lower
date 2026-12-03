import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1053
def c2574 : Cut := ⟨2574,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f2574 : AnnotatedLeaf := [⟨⟨1025855649735234,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4719469200567506,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5526243246794670,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2971077426277306,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9499432697005881,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨450091477041847,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31901073284615513,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2142053003773046,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3912335947233344,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9909962104883584,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2574 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (1,2) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done) (.branch (1,0) .done (.branch (2,3) (.branch (1,2) (.branch (0,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done) .done)))
theorem check2574 : FifthStrict.CornerKernel.rawCheck f2574 t2574 c2574.box = true := by decide +kernel
theorem area2574 : StrictCut c2574 := physical c2574 f2574 t2574 check2574
def c25967 : Cut := ⟨25967,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-13598483966856393),(8610882487532388,14145741577736094),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f25967 : AnnotatedLeaf := [⟨⟨21351663327288254,[4, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5374578861769351,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨45331351848870330,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t25967 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done .done)) .done) .done) (.branch (2,0) (.branch (2,1) .done (.branch (1,0) (.branch (0,3) (.branch (1,2) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done) .done)) .done))
theorem check25967 : FifthStrict.CornerKernel.rawCheck f25967 t25967 c25967.box = true := by decide +kernel
theorem area25967 : StrictCut c25967 := physical c25967 f25967 t25967 check25967
def c30899 : Cut := ⟨30899,[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30899 : AnnotatedLeaf := [⟨⟨20983279974638830,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨33138733951605658,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨15342973674817465,[0, 9, 2, 10, 11, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨2592606436865981,[0, 9, 7, 8, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩]
def t30899 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,0) (.branch (0,2) (.branch (1,0) (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) (.branch (1,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done))) .done) .done) .done) .done))
theorem check30899 : FifthStrict.CornerKernel.rawCheck f30899 t30899 c30899.box = true := by decide +kernel
theorem area30899 : StrictCut c30899 := physical c30899 f30899 t30899 check30899
def c11236 : Cut := ⟨11236,[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(0,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f11236 : AnnotatedLeaf := [⟨⟨10223738525402742,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5983229104440574,[2, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10670417641674467,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23433233897097097,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21746974869313054,[2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11236 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,3) .done .done) (.branch (0,3) (.branch (2,2) (.branch (0,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done))) .done) .done)) (.branch (2,1) (.branch (2,3) .done .done) .done))
theorem check11236 : FifthStrict.CornerKernel.rawCheck f11236 t11236 c11236.box = true := by decide +kernel
theorem area11236 : StrictCut c11236 := physical c11236 f11236 t11236 check11236
def c16191 : Cut := ⟨16191,[(0,2358079250676146),(436834181187756186,438602740625763297),(0,14148475504056880),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9195569334771181,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f16191 : AnnotatedLeaf := [⟨⟨6871698596393108,[2, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6266526928090837,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22216198667225080,[2, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35481228479565992,[2, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1221941366652917,[2, 6, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t16191 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,3) (.branch (1,3) .done .done) (.branch (2,2) (.branch (1,3) .done .done) .done)) .done))) (.branch (0,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done))) .done)
theorem check16191 : FifthStrict.CornerKernel.rawCheck f16191 t16191 c16191.box = true := by decide +kernel
theorem area16191 : StrictCut c16191 := physical c16191 f16191 t16191 check16191
def c29139 : Cut := ⟨29139,[(56593902016227524,58951981266903670),(148558992792597245,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29139 : AnnotatedLeaf := [⟨⟨4344411364060603,[9, 8, 5, 1, 12]⟩,.terminal⟩,⟨⟨15896130656817183,[9, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26588339328924881,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24568045718998830,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨660666969126436,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t29139 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,2) (.branch (0,0) .done (.branch (1,1) .done .done)) .done))) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,2) (.branch (1,1) .done .done) .done)))) .done) .done)
theorem check29139 : FifthStrict.CornerKernel.rawCheck f29139 t29139 c29139.box = true := by decide +kernel
theorem area29139 : StrictCut c29139 := physical c29139 f29139 t29139 check29139
def c8370 : Cut := ⟨8370,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f8370 : AnnotatedLeaf := [⟨⟨1803371713240983,[0, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11547731242115100,[0, 2, 10, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16777090411777823,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12030421068913675,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨83410484067975,[0, 7, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29815569117812378,[0, 7, 1, 5, 12]⟩,.terminal⟩]
def t8370 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)) (.branch (1,3) .done (.branch (0,3) .done .done))) (.branch (1,0) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)))
theorem check8370 : FifthStrict.CornerKernel.rawCheck f8370 t8370 c8370.box = true := by decide +kernel
theorem area8370 : StrictCut c8370 := physical c8370 f8370 t8370 check8370
def c15848 : Cut := ⟨15848,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-3399620991714099,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f15848 : AnnotatedLeaf := [⟨⟨22063413243267617,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11525790664552795,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11255496143862770,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨842238919743878,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 9 .terminal)⟩,⟨⟨25782443881749473,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨588211184751399,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15848 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done))) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,2) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done))))
theorem check15848 : FifthStrict.CornerKernel.rawCheck f15848 t15848 c15848.box = true := by decide +kernel
theorem area15848 : StrictCut c15848 := physical c15848 f15848 t15848 check15848
def cuts : List Cut := [c2574,c25967,c30899,c11236,c16191,c29139,c8370,c15848]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2574
  · exact area25967
  · exact area30899
  · exact area11236
  · exact area16191
  · exact area29139
  · exact area8370
  · exact area15848
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1053
