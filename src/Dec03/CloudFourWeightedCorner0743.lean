import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0743
def c19334 : Cut := ⟨19334,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19334 : AnnotatedLeaf := [⟨⟨22630571603717136,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1841527362167415,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14528531030345020,[0, 2, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11589513045342676,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21467450996355687,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19334 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))
def c19414 : Cut := ⟨19414,[(66026219018932111,70742377520284405),(309497901651244261,310382181370247816),(0,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19414 : AnnotatedLeaf := [⟨⟨26527466704217963,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5740863825222797,[0, 9, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11517237056326733,[7, 10, 3, 5, 0]⟩,.terminal⟩,⟨⟨9597639036172585,[0, 9, 6, 2, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18674387415987857,[0, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t19414 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) (.branch (1,0) .done .done)))
def c19535 : Cut := ⟨19535,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19535 : AnnotatedLeaf := [⟨⟨22598014829841852,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22079204332628035,[9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6935373651523636,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨946660675951883,[0, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19498340547982527,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19535 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)
def c19598 : Cut := ⟨19598,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19598 : AnnotatedLeaf := [⟨⟨7489892585147508,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2121668770826738,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6168330802103620,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9901021611140998,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46376680268709068,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t19598 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def c19641 : Cut := ⟨19641,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19641 : AnnotatedLeaf := [⟨⟨28425806465520035,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15996264916011372,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12070783433739284,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5306980701360629,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10257758521296613,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19641 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done)))
def c19686 : Cut := ⟨19686,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(1768559438007110,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f19686 : AnnotatedLeaf := [⟨⟨17390016718954764,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6665309434109824,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨23174366725718699,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13710536840234695,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11117364318909951,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19686 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done)
def c19693 : Cut := ⟨19693,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5779355685913967),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f19693 : AnnotatedLeaf := [⟨⟨13018837332147769,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18316241573953776,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22780927794700782,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1360188472500701,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16581398864624906,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t19693 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,0) .done .done))))
def c19830 : Cut := ⟨19830,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19830 : AnnotatedLeaf := [⟨⟨8764178966010180,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12545390548626531,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18091972040285921,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21473587370473814,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11182465112531487,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19830 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done)))
def cuts : List Cut := [c19334,c19414,c19535,c19598,c19641,c19686,c19693,c19830]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19334,t19334,c19334.box),(f19414,t19414,c19414.box),(f19535,t19535,c19535.box),(f19598,t19598,c19598.box),(f19641,t19641,c19641.box),(f19686,t19686,c19686.box),(f19693,t19693,c19693.box),(f19830,t19830,c19830.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19334 : FifthStrict.CornerKernel.rawCheck f19334 t19334 c19334.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19334 : StrictCut c19334 := physical c19334 f19334 t19334 check19334
theorem check19414 : FifthStrict.CornerKernel.rawCheck f19414 t19414 c19414.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19414 : StrictCut c19414 := physical c19414 f19414 t19414 check19414
theorem check19535 : FifthStrict.CornerKernel.rawCheck f19535 t19535 c19535.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19535 : StrictCut c19535 := physical c19535 f19535 t19535 check19535
theorem check19598 : FifthStrict.CornerKernel.rawCheck f19598 t19598 c19598.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19598 : StrictCut c19598 := physical c19598 f19598 t19598 check19598
theorem check19641 : FifthStrict.CornerKernel.rawCheck f19641 t19641 c19641.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19641 : StrictCut c19641 := physical c19641 f19641 t19641 check19641
theorem check19686 : FifthStrict.CornerKernel.rawCheck f19686 t19686 c19686.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19686 : StrictCut c19686 := physical c19686 f19686 t19686 check19686
theorem check19693 : FifthStrict.CornerKernel.rawCheck f19693 t19693 c19693.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19693 : StrictCut c19693 := physical c19693 f19693 t19693 check19693
theorem check19830 : FifthStrict.CornerKernel.rawCheck f19830 t19830 c19830.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19830 : StrictCut c19830 := physical c19830 f19830 t19830 check19830
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19334
  · exact area19414
  · exact area19535
  · exact area19598
  · exact area19641
  · exact area19686
  · exact area19693
  · exact area19830
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0743
