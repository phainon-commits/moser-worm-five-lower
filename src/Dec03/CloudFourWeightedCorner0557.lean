import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0557
def c31702 : Cut := ⟨31702,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f31702 : AnnotatedLeaf := [⟨⟨23792801747125156,[4, 0, 9, 6, 2, 10, 1, 8]⟩,.terminal⟩,⟨⟨20147571995772818,[4, 0, 6, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨11802251213826155,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16314969081203805,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31702 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c31882 : Cut := ⟨31882,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31882 : AnnotatedLeaf := [⟨⟨6521526942467168,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30165769228933234,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27179650143144515,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8190647723383017,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31882 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c31902 : Cut := ⟨31902,[(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31902 : AnnotatedLeaf := [⟨⟨22553047671168468,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9104046246395035,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26260902965729545,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14139597154634885,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t31902 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c31906 : Cut := ⟨31906,[(63668139768255964,66026219018932111),(339563412097365133,340447691816368688),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31906 : AnnotatedLeaf := [⟨⟨33828565006279181,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15458823623113598,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21157767438601672,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1612437969933484,[0, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31906 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c31907 : Cut := ⟨31907,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31907 : AnnotatedLeaf := [⟨⟨26781052221501803,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18664156030268005,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5990017800473304,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20622367985684821,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t31907 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c31962 : Cut := ⟨31962,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31962 : AnnotatedLeaf := [⟨⟨15910546699357063,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7043359889460189,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10767131265392364,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38336556183718318,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31962 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c31971 : Cut := ⟨31971,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f31971 : AnnotatedLeaf := [⟨⟨9391779208975103,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27426211891327453,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20289177850193897,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14950425087431481,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t31971 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)
def c32079 : Cut := ⟨32079,[(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f32079 : AnnotatedLeaf := [⟨⟨7006263270955177,[0, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨5479824670411673,[0, 2, 6, 3, 8, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49576593656561447,[0, 6, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9994912439999636,[0, 9, 6, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t32079 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c31702,c31882,c31902,c31906,c31907,c31962,c31971,c32079]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31702,t31702,c31702.box),(f31882,t31882,c31882.box),(f31902,t31902,c31902.box),(f31906,t31906,c31906.box),(f31907,t31907,c31907.box),(f31962,t31962,c31962.box),(f31971,t31971,c31971.box),(f32079,t32079,c32079.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31702 : FifthStrict.CornerKernel.rawCheck f31702 t31702 c31702.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31702 : StrictCut c31702 := physical c31702 f31702 t31702 check31702
theorem check31882 : FifthStrict.CornerKernel.rawCheck f31882 t31882 c31882.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31882 : StrictCut c31882 := physical c31882 f31882 t31882 check31882
theorem check31902 : FifthStrict.CornerKernel.rawCheck f31902 t31902 c31902.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31902 : StrictCut c31902 := physical c31902 f31902 t31902 check31902
theorem check31906 : FifthStrict.CornerKernel.rawCheck f31906 t31906 c31906.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31906 : StrictCut c31906 := physical c31906 f31906 t31906 check31906
theorem check31907 : FifthStrict.CornerKernel.rawCheck f31907 t31907 c31907.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31907 : StrictCut c31907 := physical c31907 f31907 t31907 check31907
theorem check31962 : FifthStrict.CornerKernel.rawCheck f31962 t31962 c31962.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31962 : StrictCut c31962 := physical c31962 f31962 t31962 check31962
theorem check31971 : FifthStrict.CornerKernel.rawCheck f31971 t31971 c31971.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31971 : StrictCut c31971 := physical c31971 f31971 t31971 check31971
theorem check32079 : FifthStrict.CornerKernel.rawCheck f32079 t32079 c32079.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32079 : StrictCut c32079 := physical c32079 f32079 t32079 check32079
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31702
  · exact area31882
  · exact area31902
  · exact area31906
  · exact area31907
  · exact area31962
  · exact area31971
  · exact area32079
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0557
