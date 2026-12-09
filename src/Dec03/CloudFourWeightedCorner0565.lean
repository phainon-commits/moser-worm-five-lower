import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0565
def c6551 : Cut := ⟨6551,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6551 : AnnotatedLeaf := [⟨⟨42482779501676,[9, 5, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6758608447190020,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨23831471863479702,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨30681357322270952,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨10743673625485583,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6551 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c6576 : Cut := ⟨6576,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6576 : AnnotatedLeaf := [⟨⟨7499420328461579,[4, 0, 9, 8, 1, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5118293274379315,[9, 2, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1580156528092462,[4, 0, 9, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨434279157705981,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨57425444749288596,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6576 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c6713 : Cut := ⟨6713,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6713 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6713 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done))
def c6779 : Cut := ⟨6779,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6779 : AnnotatedLeaf := [⟨⟨2884376354094430,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨437357241950499,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7886282202583684,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48116052013996005,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12733526225303315,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6779 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)
def c6926 : Cut := ⟨6926,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,10611356628042660),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f6926 : AnnotatedLeaf := [⟨⟨19777707427220349,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6934640544497268,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8360257816787566,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33752584740937016,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3232403508485734,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6926 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))
def c7317 : Cut := ⟨7317,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7317 : AnnotatedLeaf := [⟨⟨15319955236690020,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13328874425925584,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9270535029189292,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27249451802906248,[0, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6888777543216790,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 4 7 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def t7317 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
def c7431 : Cut := ⟨7431,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f7431 : AnnotatedLeaf := [⟨⟨24044114495835446,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13834943627822831,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨928387375453684,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21263744127420322,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11986404411395652,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7431 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
def c7566 : Cut := ⟨7566,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7566 : AnnotatedLeaf := [⟨⟨5150975140270405,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5909460076469880,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27601162397389583,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨6747161888962922,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26648834534835143,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7566 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c6551,c6576,c6713,c6779,c6926,c7317,c7431,c7566]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6551,t6551,c6551.box),(f6576,t6576,c6576.box),(f6713,t6713,c6713.box),(f6779,t6779,c6779.box),(f6926,t6926,c6926.box),(f7317,t7317,c7317.box),(f7431,t7431,c7431.box),(f7566,t7566,c7566.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6551 : FifthStrict.CornerKernel.rawCheck f6551 t6551 c6551.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6551 : StrictCut c6551 := physical c6551 f6551 t6551 check6551
theorem check6576 : FifthStrict.CornerKernel.rawCheck f6576 t6576 c6576.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6576 : StrictCut c6576 := physical c6576 f6576 t6576 check6576
theorem check6713 : FifthStrict.CornerKernel.rawCheck f6713 t6713 c6713.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6713 : StrictCut c6713 := physical c6713 f6713 t6713 check6713
theorem check6779 : FifthStrict.CornerKernel.rawCheck f6779 t6779 c6779.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6779 : StrictCut c6779 := physical c6779 f6779 t6779 check6779
theorem check6926 : FifthStrict.CornerKernel.rawCheck f6926 t6926 c6926.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6926 : StrictCut c6926 := physical c6926 f6926 t6926 check6926
theorem check7317 : FifthStrict.CornerKernel.rawCheck f7317 t7317 c7317.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7317 : StrictCut c7317 := physical c7317 f7317 t7317 check7317
theorem check7431 : FifthStrict.CornerKernel.rawCheck f7431 t7431 c7431.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7431 : StrictCut c7431 := physical c7431 f7431 t7431 check7431
theorem check7566 : FifthStrict.CornerKernel.rawCheck f7566 t7566 c7566.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7566 : StrictCut c7566 := physical c7566 f7566 t7566 check7566
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6551
  · exact area6576
  · exact area6713
  · exact area6779
  · exact area6926
  · exact area7317
  · exact area7431
  · exact area7566
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0565
