import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1000
def c19392 : Cut := ⟨19392,[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19392 : AnnotatedLeaf := [⟨⟨19096503107705048,[5, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30218163644486729,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4190493744777792,[5, 12, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6476123301827155,[5, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12076310239131210,[4, 12, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t19392 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) (.branch (0,0) .done (.branch (1,0) .done .done))))
def c19681 : Cut := ⟨19681,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f19681 : AnnotatedLeaf := [⟨⟨25899779894182820,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13416454509339520,[0, 6, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16136542284495961,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨6909655143315714,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9695162206593919,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t19681 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,3) (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))
def c19728 : Cut := ⟨19728,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f19728 : AnnotatedLeaf := [⟨⟨11771746424023733,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19189014610098612,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26668799748588014,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5844967737172400,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8583065518045174,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19728 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (0,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)))) .done)
def c20286 : Cut := ⟨20286,[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20286 : AnnotatedLeaf := [⟨⟨12291393426074153,[0, 2, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨667827258859897,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21140488654929235,[0, 7, 8, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14455195206719789,[0, 9, 8, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23502689491344860,[0, 9, 8, 10, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20286 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (2,0) .done .done)))) .done)))
def c20391 : Cut := ⟨20391,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]⟩
def f20391 : AnnotatedLeaf := [⟨⟨25602552865084877,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16100552775002290,[9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨11106679690923601,[7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨15875323938585007,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3372484768332159,[7, 1, 5, 12, 0]⟩,.terminal⟩]
def t20391 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done)) .done))
def c20969 : Cut := ⟨20969,[(70742377520284405,71921417145622478),(341331971535372243,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f20969 : AnnotatedLeaf := [⟨⟨5992774934201203,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1059028945306923,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16580545542015763,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1344679587248832,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47080565029155213,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20969 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done) .done) .done))
def c21645 : Cut := ⟨21645,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21645 : AnnotatedLeaf := [⟨⟨16421236827066010,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12560972439437453,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨24998090700851593,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9213843149833043,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8863450920739834,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21645 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)) .done) .done))
def c21789 : Cut := ⟨21789,[(61310060517579817,66026219018932111),(339563412097365133,360786125353450453),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-19037877553598949,-10878787173485114),(-12916323731298583,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21789 : AnnotatedLeaf := [⟨⟨2393629620714967,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20969124599608924,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16851778612326605,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13825440658495668,[2, 10, 1, 5, 9]⟩,.terminal⟩,⟨⟨18017620546781769,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t21789 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,2) (.branch (0,1) .done .done) .done)) .done))))
def cuts : List Cut := [c19392,c19681,c19728,c20286,c20391,c20969,c21645,c21789]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19392,t19392,c19392.box),(f19681,t19681,c19681.box),(f19728,t19728,c19728.box),(f20286,t20286,c20286.box),(f20391,t20391,c20391.box),(f20969,t20969,c20969.box),(f21645,t21645,c21645.box),(f21789,t21789,c21789.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19392 : FifthStrict.CornerKernel.rawCheck f19392 t19392 c19392.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19392 : StrictCut c19392 := physical c19392 f19392 t19392 check19392
theorem check19681 : FifthStrict.CornerKernel.rawCheck f19681 t19681 c19681.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19681 : StrictCut c19681 := physical c19681 f19681 t19681 check19681
theorem check19728 : FifthStrict.CornerKernel.rawCheck f19728 t19728 c19728.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19728 : StrictCut c19728 := physical c19728 f19728 t19728 check19728
theorem check20286 : FifthStrict.CornerKernel.rawCheck f20286 t20286 c20286.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20286 : StrictCut c20286 := physical c20286 f20286 t20286 check20286
theorem check20391 : FifthStrict.CornerKernel.rawCheck f20391 t20391 c20391.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20391 : StrictCut c20391 := physical c20391 f20391 t20391 check20391
theorem check20969 : FifthStrict.CornerKernel.rawCheck f20969 t20969 c20969.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20969 : StrictCut c20969 := physical c20969 f20969 t20969 check20969
theorem check21645 : FifthStrict.CornerKernel.rawCheck f21645 t21645 c21645.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21645 : StrictCut c21645 := physical c21645 f21645 t21645 check21645
theorem check21789 : FifthStrict.CornerKernel.rawCheck f21789 t21789 c21789.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21789 : StrictCut c21789 := physical c21789 f21789 t21789 check21789
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19392
  · exact area19681
  · exact area19728
  · exact area20286
  · exact area20391
  · exact area20969
  · exact area21645
  · exact area21789
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1000
