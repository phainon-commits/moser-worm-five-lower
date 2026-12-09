import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0948
def c6150 : Cut := ⟨6150,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6150 : AnnotatedLeaf := [⟨⟨17293520376846829,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24848695204192837,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16030743033641118,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9621337779666681,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4263297643580469,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6150 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) (.branch (2,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done) .done))
def c6655 : Cut := ⟨6655,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,0),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4574531321501583,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f6655 : AnnotatedLeaf := [⟨⟨3874268708986238,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8110752424761688,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2288772495417287,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11759979286562131,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46023821122200590,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t6655 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done)) .done)
def c6693 : Cut := ⟨6693,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6693 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6693 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done))
def c6948 : Cut := ⟨6948,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6948 : AnnotatedLeaf := [⟨⟨11281963380018600,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2207389995696342,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22485855095163750,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17869675065385178,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18212710501664064,[2, 10, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t6948 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done) .done))
def c7124 : Cut := ⟨7124,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19935192397466786,-16318180760227671),(-10763603109415486,-9114244413564035),(-13598483966856393,-10878787173485114),(-14846075098798239,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7124 : AnnotatedLeaf := [⟨⟨4255290455352489,[8, 5, 1, 4, 9]⟩,.terminal⟩,⟨⟨127951084466079,[9, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29486411427156979,[2, 5, 10, 1, 6, 4, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨11799869277997638,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨26388071792954749,[4, 0, 8, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩]
def t7124 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))) .done)
def c7334 : Cut := ⟨7334,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f7334 : AnnotatedLeaf := [⟨⟨12519320628026088,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10268452300608100,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25362768492092295,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7587998574672581,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16319054042528869,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t7334 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done .done)))) .done) .done)
def c7335 : Cut := ⟨7335,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f7335 : AnnotatedLeaf := [⟨⟨6632164454061852,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21851381444904592,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23860445669413073,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3020301331916747,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16693301137631670,[2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t7335 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done)) .done)
def c7465 : Cut := ⟨7465,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f7465 : AnnotatedLeaf := [⟨⟨2878680561573702,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10923538398147180,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14660582566728359,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13862935192860399,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29731857318618294,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t7465 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)) .done) .done)
def cuts : List Cut := [c6150,c6655,c6693,c6948,c7124,c7334,c7335,c7465]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6150,t6150,c6150.box),(f6655,t6655,c6655.box),(f6693,t6693,c6693.box),(f6948,t6948,c6948.box),(f7124,t7124,c7124.box),(f7334,t7334,c7334.box),(f7335,t7335,c7335.box),(f7465,t7465,c7465.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6150 : FifthStrict.CornerKernel.rawCheck f6150 t6150 c6150.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6150 : StrictCut c6150 := physical c6150 f6150 t6150 check6150
theorem check6655 : FifthStrict.CornerKernel.rawCheck f6655 t6655 c6655.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6655 : StrictCut c6655 := physical c6655 f6655 t6655 check6655
theorem check6693 : FifthStrict.CornerKernel.rawCheck f6693 t6693 c6693.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6693 : StrictCut c6693 := physical c6693 f6693 t6693 check6693
theorem check6948 : FifthStrict.CornerKernel.rawCheck f6948 t6948 c6948.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6948 : StrictCut c6948 := physical c6948 f6948 t6948 check6948
theorem check7124 : FifthStrict.CornerKernel.rawCheck f7124 t7124 c7124.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7124 : StrictCut c7124 := physical c7124 f7124 t7124 check7124
theorem check7334 : FifthStrict.CornerKernel.rawCheck f7334 t7334 c7334.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7334 : StrictCut c7334 := physical c7334 f7334 t7334 check7334
theorem check7335 : FifthStrict.CornerKernel.rawCheck f7335 t7335 c7335.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7335 : StrictCut c7335 := physical c7335 f7335 t7335 check7335
theorem check7465 : FifthStrict.CornerKernel.rawCheck f7465 t7465 c7465.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7465 : StrictCut c7465 := physical c7465 f7465 t7465 check7465
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6150
  · exact area6655
  · exact area6693
  · exact area6948
  · exact area7124
  · exact area7334
  · exact area7335
  · exact area7465
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0948
