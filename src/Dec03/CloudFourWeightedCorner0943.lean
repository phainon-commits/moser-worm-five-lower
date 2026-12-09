import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0943
def c28378 : Cut := ⟨28378,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f28378 : AnnotatedLeaf := [⟨⟨6372733408576873,[2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42187716522825483,[4, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1506613610868630,[2, 7, 10, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21990530495656948,[4, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28378 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) (.branch (1,1) (.branch (0,1) .done .done) .done) .done) .done) .done))
def c28465 : Cut := ⟨28465,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f28465 : AnnotatedLeaf := [⟨⟨6737339292711387,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13460597306554583,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12886981027202190,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38972676411459774,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28465 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done)))))
def c28751 : Cut := ⟨28751,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28751 : AnnotatedLeaf := [⟨⟨11600654374348897,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨15496250177845459,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨40309275598348703,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4651413887384875,[0, 6, 2, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t28751 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) (.branch (0,1) .done .done)) .done))
def c28913 : Cut := ⟨28913,[(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f28913 : AnnotatedLeaf := [⟨⟨303284360771023,[9, 1, 11, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12919921940176788,[9, 5, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10818275882961316,[9, 1, 11, 6, 7, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨48016111854018807,[9, 1, 11, 4, 12]⟩,.terminal⟩]
def t28913 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) (.branch (1,1) .done .done))) .done) .done)
def c29009 : Cut := ⟨29009,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29009 : AnnotatedLeaf := [⟨⟨18182286434579674,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15864582096868991,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨6672926065914821,[0, 9, 5, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31337799440564447,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t29009 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))) .done)
def c29435 : Cut := ⟨29435,[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-12916323731298583,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)]⟩
def f29435 : AnnotatedLeaf := [⟨⟨28729560541017502,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨453824131570422,[0, 2, 10, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2311220090995992,[0, 7, 8, 3, 4]⟩,.terminal⟩,⟨⟨40562989274344018,[0, 7, 8, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t29435 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done)))) .done)
def c29622 : Cut := ⟨29622,[(9432317002704587,18864634005409174),(318340698841279812,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]⟩
def f29622 : AnnotatedLeaf := [⟨⟨6928640164526542,[5, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21584067442747052,[2, 10, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27524682628805547,[4, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16020203801848793,[2, 10, 1, 8, 5]⟩,.terminal⟩]
def t29622 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done) .done)))
def c29635 : Cut := ⟨29635,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f29635 : AnnotatedLeaf := [⟨⟨12048977064330367,[2, 7, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5542137123374318,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21883895200428792,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32582584649794457,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t29635 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done)))
def cuts : List Cut := [c28378,c28465,c28751,c28913,c29009,c29435,c29622,c29635]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28378,t28378,c28378.box),(f28465,t28465,c28465.box),(f28751,t28751,c28751.box),(f28913,t28913,c28913.box),(f29009,t29009,c29009.box),(f29435,t29435,c29435.box),(f29622,t29622,c29622.box),(f29635,t29635,c29635.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28378 : FifthStrict.CornerKernel.rawCheck f28378 t28378 c28378.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28378 : StrictCut c28378 := physical c28378 f28378 t28378 check28378
theorem check28465 : FifthStrict.CornerKernel.rawCheck f28465 t28465 c28465.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28465 : StrictCut c28465 := physical c28465 f28465 t28465 check28465
theorem check28751 : FifthStrict.CornerKernel.rawCheck f28751 t28751 c28751.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28751 : StrictCut c28751 := physical c28751 f28751 t28751 check28751
theorem check28913 : FifthStrict.CornerKernel.rawCheck f28913 t28913 c28913.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28913 : StrictCut c28913 := physical c28913 f28913 t28913 check28913
theorem check29009 : FifthStrict.CornerKernel.rawCheck f29009 t29009 c29009.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29009 : StrictCut c29009 := physical c29009 f29009 t29009 check29009
theorem check29435 : FifthStrict.CornerKernel.rawCheck f29435 t29435 c29435.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29435 : StrictCut c29435 := physical c29435 f29435 t29435 check29435
theorem check29622 : FifthStrict.CornerKernel.rawCheck f29622 t29622 c29622.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29622 : StrictCut c29622 := physical c29622 f29622 t29622 check29622
theorem check29635 : FifthStrict.CornerKernel.rawCheck f29635 t29635 c29635.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29635 : StrictCut c29635 := physical c29635 f29635 t29635 check29635
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28378
  · exact area28465
  · exact area28751
  · exact area28913
  · exact area29009
  · exact area29435
  · exact area29622
  · exact area29635
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0943
