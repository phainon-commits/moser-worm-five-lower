import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0534
def c18079 : Cut := ⟨18079,[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-11854583185611390,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]⟩
def f18079 : AnnotatedLeaf := [⟨⟨12905819450564290,[0, 8, 5, 1, 3, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3157253559642415,[0, 8, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42792675074029509,[0, 8, 2, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13201845953691720,[5, 1, 3, 4, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t18079 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))
def c18149 : Cut := ⟨18149,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18149 : AnnotatedLeaf := [⟨⟨5519591100352976,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨517034566787002,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8457181270006066,[4, 7, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57563787100781891,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18149 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def c18226 : Cut := ⟨18226,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18226 : AnnotatedLeaf := [⟨⟨26545805892849580,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17146084198229517,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15082339354651986,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13283364592196851,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t18226 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
def c18370 : Cut := ⟨18370,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,11997002137923593),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18370 : AnnotatedLeaf := [⟨⟨21164081319999976,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19330818603572476,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1913599439709672,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29649094674645809,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t18370 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done))
def c18415 : Cut := ⟨18415,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-6799241983428197),(-6458161865649292,-2612187223354660),(-5439393586742557,0),(0,1076360310941548)]⟩
def f18415 : AnnotatedLeaf := [⟨⟨13395688965306125,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8460303877386518,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42310593527692194,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7891007667543098,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18415 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def c18516 : Cut := ⟨18516,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18516 : AnnotatedLeaf := [⟨⟨1361872170242991,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10762543286322375,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11182297938913319,[0, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48750880642449249,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18516 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))
def c18527 : Cut := ⟨18527,[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18527 : AnnotatedLeaf := [⟨⟨14340697001285409,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37781067145641287,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9762804697425117,[0, 9, 6, 7, 8, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10173025193576121,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t18527 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def c18599 : Cut := ⟨18599,[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4266982664676271),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18599 : AnnotatedLeaf := [⟨⟨14983401452709404,[0, 2, 12, 1, 5, 10]⟩,.terminal⟩,⟨⟨11437517794487534,[0, 2, 1, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨30555047452248037,[0, 6, 7, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15081627338482958,[7, 1, 10, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t18599 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
def cuts : List Cut := [c18079,c18149,c18226,c18370,c18415,c18516,c18527,c18599]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18079,t18079,c18079.box),(f18149,t18149,c18149.box),(f18226,t18226,c18226.box),(f18370,t18370,c18370.box),(f18415,t18415,c18415.box),(f18516,t18516,c18516.box),(f18527,t18527,c18527.box),(f18599,t18599,c18599.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18079 : FifthStrict.CornerKernel.rawCheck f18079 t18079 c18079.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18079 : StrictCut c18079 := physical c18079 f18079 t18079 check18079
theorem check18149 : FifthStrict.CornerKernel.rawCheck f18149 t18149 c18149.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18149 : StrictCut c18149 := physical c18149 f18149 t18149 check18149
theorem check18226 : FifthStrict.CornerKernel.rawCheck f18226 t18226 c18226.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18226 : StrictCut c18226 := physical c18226 f18226 t18226 check18226
theorem check18370 : FifthStrict.CornerKernel.rawCheck f18370 t18370 c18370.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18370 : StrictCut c18370 := physical c18370 f18370 t18370 check18370
theorem check18415 : FifthStrict.CornerKernel.rawCheck f18415 t18415 c18415.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18415 : StrictCut c18415 := physical c18415 f18415 t18415 check18415
theorem check18516 : FifthStrict.CornerKernel.rawCheck f18516 t18516 c18516.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18516 : StrictCut c18516 := physical c18516 f18516 t18516 check18516
theorem check18527 : FifthStrict.CornerKernel.rawCheck f18527 t18527 c18527.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18527 : StrictCut c18527 := physical c18527 f18527 t18527 check18527
theorem check18599 : FifthStrict.CornerKernel.rawCheck f18599 t18599 c18599.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18599 : StrictCut c18599 := physical c18599 f18599 t18599 check18599
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18079
  · exact area18149
  · exact area18226
  · exact area18370
  · exact area18415
  · exact area18516
  · exact area18527
  · exact area18599
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0534
