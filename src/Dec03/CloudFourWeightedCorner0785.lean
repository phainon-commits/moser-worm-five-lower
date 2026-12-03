import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0785
def c15904 : Cut := ⟨15904,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]⟩
def f15904 : AnnotatedLeaf := [⟨⟨6360726949724764,[2, 7, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨402265409424545,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18999099596253149,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2592409861157036,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5702431181164296,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16106415292689206,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21894245747514936,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15904 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)
theorem check15904 : FifthStrict.CornerKernel.rawCheck f15904 t15904 c15904.box = true := by decide +kernel
theorem area15904 : StrictCut c15904 := physical c15904 f15904 t15904 check15904
def c15954 : Cut := ⟨15954,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15954 : AnnotatedLeaf := [⟨⟨918297366733335,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨121138327180169,[0, 6, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35120763824155771,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22569687426956488,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨800125434526924,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10189884364737987,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2337697293637258,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15954 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) (.branch (2,0) .done .done)))
theorem check15954 : FifthStrict.CornerKernel.rawCheck f15954 t15954 c15954.box = true := by decide +kernel
theorem area15954 : StrictCut c15954 := physical c15954 f15954 t15954 check15954
def c15958 : Cut := ⟨15958,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12336469066315973,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15958 : AnnotatedLeaf := [⟨⟨918297366733335,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨121138327180169,[0, 6, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35120763824155771,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22569687426956488,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨800125434526924,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10189884364737987,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2337697293637258,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15958 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) (.branch (2,0) .done .done)))
theorem check15958 : FifthStrict.CornerKernel.rawCheck f15958 t15958 c15958.box = true := by decide +kernel
theorem area15958 : StrictCut c15958 := physical c15958 f15958 t15958 check15958
def c16157 : Cut := ⟨16157,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16157 : AnnotatedLeaf := [⟨⟨1621156652202853,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨106103366175071,[2, 1, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6665271322307849,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13354210754034659,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13124688509762293,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26599740425580151,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10586423007865056,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t16157 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done)
theorem check16157 : FifthStrict.CornerKernel.rawCheck f16157 t16157 c16157.box = true := by decide +kernel
theorem area16157 : StrictCut c16157 := physical c16157 f16157 t16157 check16157
def c16374 : Cut := ⟨16374,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10600950384697433,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16374 : AnnotatedLeaf := [⟨⟨8413223102766799,[2, 7, 3, 1, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10755017158855490,[0, 6, 2, 7, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6634736838111412,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11322182913873585,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14468757685352021,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17537589806853312,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2926086532115314,[2, 7, 3, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t16374 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))
theorem check16374 : FifthStrict.CornerKernel.rawCheck f16374 t16374 c16374.box = true := by decide +kernel
theorem area16374 : StrictCut c16374 := physical c16374 f16374 t16374 check16374
def c16554 : Cut := ⟨16554,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16554 : AnnotatedLeaf := [⟨⟨15649866303656788,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3476346563289,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4733385381301351,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5996411464795878,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21337595718039416,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14280306742421014,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10056552081150196,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16554 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))
theorem check16554 : FifthStrict.CornerKernel.rawCheck f16554 t16554 c16554.box = true := by decide +kernel
theorem area16554 : StrictCut c16554 := physical c16554 f16554 t16554 check16554
def c16555 : Cut := ⟨16555,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16555 : AnnotatedLeaf := [⟨⟨15649866303656788,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3476346563289,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4733385381301351,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5996411464795878,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21337595718039416,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14280306742421014,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10056552081150196,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16555 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))
theorem check16555 : FifthStrict.CornerKernel.rawCheck f16555 t16555 c16555.box = true := by decide +kernel
theorem area16555 : StrictCut c16555 := physical c16555 f16555 t16555 check16555
def c16605 : Cut := ⟨16605,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f16605 : AnnotatedLeaf := [⟨⟨1375948693295894,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨3694941564903164,[0, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨8882633075754843,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21694164673023166,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨20228436541011655,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10340508299110507,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5840961190828704,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 9 .terminal)⟩]
def t16605 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)
theorem check16605 : FifthStrict.CornerKernel.rawCheck f16605 t16605 c16605.box = true := by decide +kernel
theorem area16605 : StrictCut c16605 := physical c16605 f16605 t16605 check16605
def cuts : List Cut := [c15904,c15954,c15958,c16157,c16374,c16554,c16555,c16605]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15904
  · exact area15954
  · exact area15958
  · exact area16157
  · exact area16374
  · exact area16554
  · exact area16555
  · exact area16605
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0785
