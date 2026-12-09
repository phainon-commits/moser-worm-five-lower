import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0317
def c9568 : Cut := ⟨9568,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9568 : AnnotatedLeaf := [⟨⟨13031349917179673,[4, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨24904756491908808,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨10839431045003853,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23282056583835600,[0, 2, 1, 4, 7]⟩,.terminal⟩]
def t9568 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c9571 : Cut := ⟨9571,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9571 : AnnotatedLeaf := [⟨⟨34248040401445187,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨3561513235037560,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17124020200722593,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17124020200722593,[0, 9, 2, 1, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t9571 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done .done))
def c9698 : Cut := ⟨9698,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332236649927277),(-5439393586742557,-2719696793371279),(-2152720621883098,-772669977988999)]⟩
def f9698 : AnnotatedLeaf := [⟨⟨17954177167898320,[2, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9277740860650679,[6, 2, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨22804921388248343,[2, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22020754621130592,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t9698 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c9699 : Cut := ⟨9699,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12257834055094263,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9699 : AnnotatedLeaf := [⟨⟨2197290117293000,[4, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27230301200253976,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34160732788625895,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8469269931755063,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t9699 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) .done .done))
def c9754 : Cut := ⟨9754,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9754 : AnnotatedLeaf := [⟨⟨28618131441612653,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨908425619556901,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6275680470043388,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨36255356506714992,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t9754 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c9961 : Cut := ⟨9961,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f9961 : AnnotatedLeaf := [⟨⟨857422103341199,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31811235519315409,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24326157166598090,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15062779248673237,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t9961 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done .done) .done)
def c10136 : Cut := ⟨10136,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10136 : AnnotatedLeaf := [⟨⟨2072817685236695,[0, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2543592068767848,[0, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26785840232452841,[4, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨40655344051470550,[4, 0, 8, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t10136 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c10275 : Cut := ⟨10275,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10275 : AnnotatedLeaf := [⟨⟨1869516839376283,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25219716272280919,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43950310629230993,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1018050297039740,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10275 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c9568,c9571,c9698,c9699,c9754,c9961,c10136,c10275]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9568,t9568,c9568.box),(f9571,t9571,c9571.box),(f9698,t9698,c9698.box),(f9699,t9699,c9699.box),(f9754,t9754,c9754.box),(f9961,t9961,c9961.box),(f10136,t10136,c10136.box),(f10275,t10275,c10275.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9568 : FifthStrict.CornerKernel.rawCheck f9568 t9568 c9568.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9568 : StrictCut c9568 := physical c9568 f9568 t9568 check9568
theorem check9571 : FifthStrict.CornerKernel.rawCheck f9571 t9571 c9571.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9571 : StrictCut c9571 := physical c9571 f9571 t9571 check9571
theorem check9698 : FifthStrict.CornerKernel.rawCheck f9698 t9698 c9698.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9698 : StrictCut c9698 := physical c9698 f9698 t9698 check9698
theorem check9699 : FifthStrict.CornerKernel.rawCheck f9699 t9699 c9699.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9699 : StrictCut c9699 := physical c9699 f9699 t9699 check9699
theorem check9754 : FifthStrict.CornerKernel.rawCheck f9754 t9754 c9754.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9754 : StrictCut c9754 := physical c9754 f9754 t9754 check9754
theorem check9961 : FifthStrict.CornerKernel.rawCheck f9961 t9961 c9961.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9961 : StrictCut c9961 := physical c9961 f9961 t9961 check9961
theorem check10136 : FifthStrict.CornerKernel.rawCheck f10136 t10136 c10136.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10136 : StrictCut c10136 := physical c10136 f10136 t10136 check10136
theorem check10275 : FifthStrict.CornerKernel.rawCheck f10275 t10275 c10275.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10275 : StrictCut c10275 := physical c10275 f10275 t10275 check10275
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9568
  · exact area9571
  · exact area9698
  · exact area9699
  · exact area9754
  · exact area9961
  · exact area10136
  · exact area10275
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0317
