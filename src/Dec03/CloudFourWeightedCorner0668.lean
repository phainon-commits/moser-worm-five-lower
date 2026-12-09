import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0668
def c7499 : Cut := ⟨7499,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7499 : AnnotatedLeaf := [⟨⟨27123879771964924,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32690253539151494,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12243460726811517,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def t7499 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))
def c7687 : Cut := ⟨7687,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8512513783607452,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7687 : AnnotatedLeaf := [⟨⟨51705039227934671,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1256097170630054,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19096457639363210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t7687 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))
def c7817 : Cut := ⟨7817,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f7817 : AnnotatedLeaf := [⟨⟨14054885036159683,[0, 9, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10262311984783611,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨47740397016984640,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t7817 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)
def c7922 : Cut := ⟨7922,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7922 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7922 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c7924 : Cut := ⟨7924,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7924 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7924 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c7925 : Cut := ⟨7925,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7925 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7925 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c7930 : Cut := ⟨7930,[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7930 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7930 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c7932 : Cut := ⟨7932,[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7932 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7932 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def cuts : List Cut := [c7499,c7687,c7817,c7922,c7924,c7925,c7930,c7932]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7499,t7499,c7499.box),(f7687,t7687,c7687.box),(f7817,t7817,c7817.box),(f7922,t7922,c7922.box),(f7924,t7924,c7924.box),(f7925,t7925,c7925.box),(f7930,t7930,c7930.box),(f7932,t7932,c7932.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7499 : FifthStrict.CornerKernel.rawCheck f7499 t7499 c7499.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7499 : StrictCut c7499 := physical c7499 f7499 t7499 check7499
theorem check7687 : FifthStrict.CornerKernel.rawCheck f7687 t7687 c7687.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7687 : StrictCut c7687 := physical c7687 f7687 t7687 check7687
theorem check7817 : FifthStrict.CornerKernel.rawCheck f7817 t7817 c7817.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7817 : StrictCut c7817 := physical c7817 f7817 t7817 check7817
theorem check7922 : FifthStrict.CornerKernel.rawCheck f7922 t7922 c7922.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7922 : StrictCut c7922 := physical c7922 f7922 t7922 check7922
theorem check7924 : FifthStrict.CornerKernel.rawCheck f7924 t7924 c7924.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7924 : StrictCut c7924 := physical c7924 f7924 t7924 check7924
theorem check7925 : FifthStrict.CornerKernel.rawCheck f7925 t7925 c7925.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7925 : StrictCut c7925 := physical c7925 f7925 t7925 check7925
theorem check7930 : FifthStrict.CornerKernel.rawCheck f7930 t7930 c7930.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7930 : StrictCut c7930 := physical c7930 f7930 t7930 check7930
theorem check7932 : FifthStrict.CornerKernel.rawCheck f7932 t7932 c7932.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7932 : StrictCut c7932 := physical c7932 f7932 t7932 check7932
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7499
  · exact area7687
  · exact area7817
  · exact area7922
  · exact area7924
  · exact area7925
  · exact area7930
  · exact area7932
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0668
