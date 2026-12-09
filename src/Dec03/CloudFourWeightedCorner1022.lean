import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1022
def c2515 : Cut := ⟨2515,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-8159090380113836,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2515 : AnnotatedLeaf := [⟨⟨11173710763374226,[4, 0, 2, 1]⟩,.terminal⟩,⟨⟨2728248444516511,[0, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24944791114695528,[8, 3, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨18593396769959453,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨14617446945382216,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t2515 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) (.branch (0,0) (.branch (0,2) (.branch (1,2) (.branch (0,3) .done .done) .done) .done) .done)) .done)
def c4081 : Cut := ⟨4081,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4081 : AnnotatedLeaf := [⟨⟨3824016891951423,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2593266484427368,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32497380796242656,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19016920611179333,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14126009254127153,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4081 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))))) .done) .done)
def c4469 : Cut := ⟨4469,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4469 : AnnotatedLeaf := [⟨⟨4460539234152528,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30638022204128276,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4796612898384069,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨3636638108242413,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28525781593020647,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t4469 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,0) (.branch (1,1) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done) .done))) .done)
def c7338 : Cut := ⟨7338,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f7338 : AnnotatedLeaf := [⟨⟨25740224230756297,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28288730555379,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8303355592100477,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28223635310193143,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9762090174322637,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t7338 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) (.branch (0,1) .done .done))) .done)) .done)
def c8349 : Cut := ⟨8349,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8349 : AnnotatedLeaf := [⟨⟨17786405399642218,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34233227411971663,[2, 10, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9199265601114951,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5607496747873638,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5231198877325464,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t8349 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) (.branch (2,2) (.branch (0,3) .done .done) .done) .done)))) .done) .done)
def c9198 : Cut := ⟨9198,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9198 : AnnotatedLeaf := [⟨⟨5444066233485540,[0, 8, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨4604380747486228,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20183206998040365,[8, 10, 3, 6, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23849304556568492,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17976635502347309,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t9198 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done) .done))) .done)
def c11822 : Cut := ⟨11822,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,14148475504056880),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(97308016140698,4305441243766194)]⟩
def f11822 : AnnotatedLeaf := [⟨⟨9949345955718624,[7, 9, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨6147371049437838,[4, 7, 0, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16091761604414474,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨593634959266423,[4, 7, 9, 1, 11]⟩,.terminal⟩,⟨⟨39275480469090574,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩]
def t11822 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done .done) (.branch (1,1) (.branch (2,2) (.branch (2,1) .done .done) .done) .done))) .done) .done)
def c13303 : Cut := ⟨13303,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13303 : AnnotatedLeaf := [⟨⟨16223089684248231,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3597599901463649,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21722148693735508,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18053083223355081,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12461672535125464,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t13303 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (2,1) (.branch (0,2) (.branch (0,3) .done .done) .done) .done) .done))) .done))
def cuts : List Cut := [c2515,c4081,c4469,c7338,c8349,c9198,c11822,c13303]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2515,t2515,c2515.box),(f4081,t4081,c4081.box),(f4469,t4469,c4469.box),(f7338,t7338,c7338.box),(f8349,t8349,c8349.box),(f9198,t9198,c9198.box),(f11822,t11822,c11822.box),(f13303,t13303,c13303.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2515 : FifthStrict.CornerKernel.rawCheck f2515 t2515 c2515.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2515 : StrictCut c2515 := physical c2515 f2515 t2515 check2515
theorem check4081 : FifthStrict.CornerKernel.rawCheck f4081 t4081 c4081.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4081 : StrictCut c4081 := physical c4081 f4081 t4081 check4081
theorem check4469 : FifthStrict.CornerKernel.rawCheck f4469 t4469 c4469.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4469 : StrictCut c4469 := physical c4469 f4469 t4469 check4469
theorem check7338 : FifthStrict.CornerKernel.rawCheck f7338 t7338 c7338.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7338 : StrictCut c7338 := physical c7338 f7338 t7338 check7338
theorem check8349 : FifthStrict.CornerKernel.rawCheck f8349 t8349 c8349.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8349 : StrictCut c8349 := physical c8349 f8349 t8349 check8349
theorem check9198 : FifthStrict.CornerKernel.rawCheck f9198 t9198 c9198.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9198 : StrictCut c9198 := physical c9198 f9198 t9198 check9198
theorem check11822 : FifthStrict.CornerKernel.rawCheck f11822 t11822 c11822.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11822 : StrictCut c11822 := physical c11822 f11822 t11822 check11822
theorem check13303 : FifthStrict.CornerKernel.rawCheck f13303 t13303 c13303.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13303 : StrictCut c13303 := physical c13303 f13303 t13303 check13303
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2515
  · exact area4081
  · exact area4469
  · exact area7338
  · exact area8349
  · exact area9198
  · exact area11822
  · exact area13303
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1022
