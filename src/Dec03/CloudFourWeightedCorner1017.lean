import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1017
def c29684 : Cut := ⟨29684,[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f29684 : AnnotatedLeaf := [⟨⟨39115815972797274,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15152498720407834,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17789279344722827,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t29684 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,2) (.branch (1,1) .done .done) .done)) .done) .done))) .done)
def c31488 : Cut := ⟨31488,[(56593902016227524,66026219018932111),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f31488 : AnnotatedLeaf := [⟨⟨31140686684707230,[11, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨15197817254507761,[11, 2, 12, 1, 4, 10]⟩,.terminal⟩,⟨⟨25719090098712943,[0, 6, 7, 1, 4, 10]⟩,.terminal⟩]
def t31488 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done .done))))) .done)))
def c33757 : Cut := ⟨33757,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33757 : AnnotatedLeaf := [⟨⟨25624188157694765,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6805825273305891,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨39627580606927278,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33757 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done) .done) .done))
def c33795 : Cut := ⟨33795,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f33795 : AnnotatedLeaf := [⟨⟨26786779548461940,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨15366060336120405,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29904754153345590,[0, 6, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33795 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done))) .done))
def c33945 : Cut := ⟨33945,[(71921417145622478,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33945 : AnnotatedLeaf := [⟨⟨5549699856098974,[0, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32758750479237631,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨33749143702591329,[0, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33945 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)) .done) .done))
def c4761 : Cut := ⟨4761,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4761 : AnnotatedLeaf := [⟨⟨19035684768954779,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39152973191738872,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2527160271196221,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11341775806038062,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4761 : CornerProof.Search := (.branch (0,0) (.branch (0,3) (.branch (0,1) (.branch (1,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))) .done) .done) .done) .done)
def c4841 : Cut := ⟨4841,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4841 : AnnotatedLeaf := [⟨⟨9812866999113343,[0, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15420667685918634,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22567040030951535,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24257019321944421,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4841 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done) .done))) .done)
def c6902 : Cut := ⟨6902,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6902 : AnnotatedLeaf := [⟨⟨37049203022867996,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10100280098033477,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3178695741057535,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21729415175968926,[2, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t6902 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,2) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)) .done)) .done))
def cuts : List Cut := [c29684,c31488,c33757,c33795,c33945,c4761,c4841,c6902]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29684,t29684,c29684.box),(f31488,t31488,c31488.box),(f33757,t33757,c33757.box),(f33795,t33795,c33795.box),(f33945,t33945,c33945.box),(f4761,t4761,c4761.box),(f4841,t4841,c4841.box),(f6902,t6902,c6902.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29684 : FifthStrict.CornerKernel.rawCheck f29684 t29684 c29684.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29684 : StrictCut c29684 := physical c29684 f29684 t29684 check29684
theorem check31488 : FifthStrict.CornerKernel.rawCheck f31488 t31488 c31488.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31488 : StrictCut c31488 := physical c31488 f31488 t31488 check31488
theorem check33757 : FifthStrict.CornerKernel.rawCheck f33757 t33757 c33757.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33757 : StrictCut c33757 := physical c33757 f33757 t33757 check33757
theorem check33795 : FifthStrict.CornerKernel.rawCheck f33795 t33795 c33795.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33795 : StrictCut c33795 := physical c33795 f33795 t33795 check33795
theorem check33945 : FifthStrict.CornerKernel.rawCheck f33945 t33945 c33945.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33945 : StrictCut c33945 := physical c33945 f33945 t33945 check33945
theorem check4761 : FifthStrict.CornerKernel.rawCheck f4761 t4761 c4761.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4761 : StrictCut c4761 := physical c4761 f4761 t4761 check4761
theorem check4841 : FifthStrict.CornerKernel.rawCheck f4841 t4841 c4841.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4841 : StrictCut c4841 := physical c4841 f4841 t4841 check4841
theorem check6902 : FifthStrict.CornerKernel.rawCheck f6902 t6902 c6902.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6902 : StrictCut c6902 := physical c6902 f6902 t6902 check6902
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29684
  · exact area31488
  · exact area33757
  · exact area33795
  · exact area33945
  · exact area4761
  · exact area4841
  · exact area6902
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1017
