import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0727
def c33319 : Cut := ⟨33319,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33319 : AnnotatedLeaf := [⟨⟨2697561637231549,[0, 6, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48578371519730717,[0, 6, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10729514391058398,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10052146489907270,[0, 7, 12, 1, 3, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t33319 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)
def c33388 : Cut := ⟨33388,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9149062643003164),(-10878787173485114,-8159090380113836),(-8610882487532389,-5748159656619137),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33388 : AnnotatedLeaf := [⟨⟨19791149142660928,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3231312775916095,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10677793406290806,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38357338713060106,[2, 7, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33388 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)
def c33503 : Cut := ⟨33503,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-8610882487532389),(-13938446066027803,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f33503 : AnnotatedLeaf := [⟨⟨16714195012942307,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7294405585432569,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨33709871631612440,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14339121807940618,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33503 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done))
def c33594 : Cut := ⟨33594,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f33594 : AnnotatedLeaf := [⟨⟨18329394390708707,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16314953516763493,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34558324470845812,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2854921659609922,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t33594 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))
def c33706 : Cut := ⟨33706,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-4079545190056918,-1359848396685640),(-10763603109415486,-10225422953944712),(-6799241983428197,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33706 : AnnotatedLeaf := [⟨⟨12095842386743913,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6020987505872459,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31489658946501936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22451105198809626,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33706 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def c33707 : Cut := ⟨33707,[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33707 : AnnotatedLeaf := [⟨⟨17336152099480497,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨576186141388731,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44224187753335289,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9921068043723418,[6, 2, 7, 1, 11, 12, 0]⟩,.terminal⟩]
def t33707 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c33760 : Cut := ⟨33760,[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33760 : AnnotatedLeaf := [⟨⟨9845795734321608,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23989504423214703,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23717255628787070,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14505038251604553,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33760 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)
def c33852 : Cut := ⟨33852,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33852 : AnnotatedLeaf := [⟨⟨2257738298440434,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16322236177942360,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨21331287622753437,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32146331938791703,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33852 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)
def cuts : List Cut := [c33319,c33388,c33503,c33594,c33706,c33707,c33760,c33852]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33319,t33319,c33319.box),(f33388,t33388,c33388.box),(f33503,t33503,c33503.box),(f33594,t33594,c33594.box),(f33706,t33706,c33706.box),(f33707,t33707,c33707.box),(f33760,t33760,c33760.box),(f33852,t33852,c33852.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33319 : FifthStrict.CornerKernel.rawCheck f33319 t33319 c33319.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33319 : StrictCut c33319 := physical c33319 f33319 t33319 check33319
theorem check33388 : FifthStrict.CornerKernel.rawCheck f33388 t33388 c33388.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33388 : StrictCut c33388 := physical c33388 f33388 t33388 check33388
theorem check33503 : FifthStrict.CornerKernel.rawCheck f33503 t33503 c33503.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33503 : StrictCut c33503 := physical c33503 f33503 t33503 check33503
theorem check33594 : FifthStrict.CornerKernel.rawCheck f33594 t33594 c33594.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33594 : StrictCut c33594 := physical c33594 f33594 t33594 check33594
theorem check33706 : FifthStrict.CornerKernel.rawCheck f33706 t33706 c33706.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33706 : StrictCut c33706 := physical c33706 f33706 t33706 check33706
theorem check33707 : FifthStrict.CornerKernel.rawCheck f33707 t33707 c33707.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33707 : StrictCut c33707 := physical c33707 f33707 t33707 check33707
theorem check33760 : FifthStrict.CornerKernel.rawCheck f33760 t33760 c33760.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33760 : StrictCut c33760 := physical c33760 f33760 t33760 check33760
theorem check33852 : FifthStrict.CornerKernel.rawCheck f33852 t33852 c33852.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33852 : StrictCut c33852 := physical c33852 f33852 t33852 check33852
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33319
  · exact area33388
  · exact area33503
  · exact area33594
  · exact area33706
  · exact area33707
  · exact area33760
  · exact area33852
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0727
