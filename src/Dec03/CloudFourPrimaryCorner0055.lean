import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0055
def c917 : Cut := ⟨917,[(61310060517579817,61899580330248853),(333815593923842024,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5779355685913967),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2217518413321703),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f917 : AnnotatedLeaf := [⟨⟨17852656124951296,[4, 0, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23037944002368000,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31166993910608640,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t917 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c1055 : Cut := ⟨1055,[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12133459765481038),(-16998104958570491,-16318180760227671),(13339374586471197,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f1055 : AnnotatedLeaf := [⟨⟨6270838504812032,[5, 6, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28878745662788864,[6, 0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36908009870327040,[6, 0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1055 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c1056 : Cut := ⟨1056,[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12133458324329157),(-16998104958570491,-16318180760227671),(13339385395110303,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4175096261910987)]⟩
def f1056 : AnnotatedLeaf := [⟨⟨6270838504812032,[5, 6, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28878745662788864,[6, 0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36908009870327040,[6, 0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1056 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c1198 : Cut := ⟨1198,[(58951981266903670,61310060517579817),(311708600948753149,311929670878504038),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10157009312437281),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f1198 : AnnotatedLeaf := [⟨⟨48319604043959808,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20863297932344832,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨2874692061623296,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t1198 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c2623 : Cut := ⟨2623,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f2623 : AnnotatedLeaf := [⟨⟨18065743053633792,[2, 1, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨34604952073050368,[12, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨19386898911243776,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t2623 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c2884 : Cut := ⟨2884,[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2884 : AnnotatedLeaf := [⟨⟨5629112719447552,[1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨29156371053535744,[4, 0, 9, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨37272110264944640,[1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩]
def t2884 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c2906 : Cut := ⟨2906,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2906 : AnnotatedLeaf := [⟨⟨32197996103126272,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨9304712631343360,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨30554885303458304,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t2906 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c3430 : Cut := ⟨3430,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3430 : AnnotatedLeaf := [⟨⟨45662822361251840,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨16456785856139264,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨9937985820536832,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3430 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c917,c1055,c1056,c1198,c2623,c2884,c2906,c3430]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f917,t917,c917.box),(f1055,t1055,c1055.box),(f1056,t1056,c1056.box),(f1198,t1198,c1198.box),(f2623,t2623,c2623.box),(f2884,t2884,c2884.box),(f2906,t2906,c2906.box),(f3430,t3430,c3430.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check917 : FifthStrict.CornerKernel.rawCheck f917 t917 c917.box = true := check_of_batch batchCheckOK 0 rfl
theorem area917 : StrictCut c917 := physical c917 f917 t917 check917
theorem check1055 : FifthStrict.CornerKernel.rawCheck f1055 t1055 c1055.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1055 : StrictCut c1055 := physical c1055 f1055 t1055 check1055
theorem check1056 : FifthStrict.CornerKernel.rawCheck f1056 t1056 c1056.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1056 : StrictCut c1056 := physical c1056 f1056 t1056 check1056
theorem check1198 : FifthStrict.CornerKernel.rawCheck f1198 t1198 c1198.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1198 : StrictCut c1198 := physical c1198 f1198 t1198 check1198
theorem check2623 : FifthStrict.CornerKernel.rawCheck f2623 t2623 c2623.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2623 : StrictCut c2623 := physical c2623 f2623 t2623 check2623
theorem check2884 : FifthStrict.CornerKernel.rawCheck f2884 t2884 c2884.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2884 : StrictCut c2884 := physical c2884 f2884 t2884 check2884
theorem check2906 : FifthStrict.CornerKernel.rawCheck f2906 t2906 c2906.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2906 : StrictCut c2906 := physical c2906 f2906 t2906 check2906
theorem check3430 : FifthStrict.CornerKernel.rawCheck f3430 t3430 c3430.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3430 : StrictCut c3430 := physical c3430 f3430 t3430 check3430
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area917
  · exact area1055
  · exact area1056
  · exact area1198
  · exact area2623
  · exact area2884
  · exact area2906
  · exact area3430
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0055
