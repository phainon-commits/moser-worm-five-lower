import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0259
def c5590 : Cut := ⟨5590,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-269737515217817)]⟩
def f5590 : AnnotatedLeaf := [⟨⟨24374101959501761,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14427522222760658,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33255969855665516,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t5590 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done .done))
def c5691 : Cut := ⟨5691,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5691 : AnnotatedLeaf := [⟨⟨17690764669803134,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3507527188250226,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨50859302179874575,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t5691 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c5908 : Cut := ⟨5908,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f5908 : AnnotatedLeaf := [⟨⟨44015052792207002,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11332407814409973,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16710133431310960,[0, 2, 8, 5, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t5908 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c6217 : Cut := ⟨6217,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6217 : AnnotatedLeaf := [⟨⟨25912821237826733,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨18697943889472040,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27446828910629162,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t6217 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c6229 : Cut := ⟨6229,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1290616361053923,8610882487532388),(-5439393586742557,0),(8610882487532388,16964039460773082),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6229 : AnnotatedLeaf := [⟨⟨13826439246459287,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨13905765073835038,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44325389717633610,[9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6229 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c6231 : Cut := ⟨6231,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6231 : AnnotatedLeaf := [⟨⟨32297053590875947,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27456017262666125,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12304523184385862,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t6231 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c6236 : Cut := ⟨6236,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6236 : AnnotatedLeaf := [⟨⟨19033629542257630,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13032415937225870,[4, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39991548558444435,[5, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6236 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c6239 : Cut := ⟨6239,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(898379494819747,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6239 : AnnotatedLeaf := [⟨⟨13826439246459287,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨13905765073835038,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44325389717633610,[9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6239 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c5590,c5691,c5908,c6217,c6229,c6231,c6236,c6239]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5590,t5590,c5590.box),(f5691,t5691,c5691.box),(f5908,t5908,c5908.box),(f6217,t6217,c6217.box),(f6229,t6229,c6229.box),(f6231,t6231,c6231.box),(f6236,t6236,c6236.box),(f6239,t6239,c6239.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5590 : FifthStrict.CornerKernel.rawCheck f5590 t5590 c5590.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5590 : StrictCut c5590 := physical c5590 f5590 t5590 check5590
theorem check5691 : FifthStrict.CornerKernel.rawCheck f5691 t5691 c5691.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5691 : StrictCut c5691 := physical c5691 f5691 t5691 check5691
theorem check5908 : FifthStrict.CornerKernel.rawCheck f5908 t5908 c5908.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5908 : StrictCut c5908 := physical c5908 f5908 t5908 check5908
theorem check6217 : FifthStrict.CornerKernel.rawCheck f6217 t6217 c6217.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6217 : StrictCut c6217 := physical c6217 f6217 t6217 check6217
theorem check6229 : FifthStrict.CornerKernel.rawCheck f6229 t6229 c6229.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6229 : StrictCut c6229 := physical c6229 f6229 t6229 check6229
theorem check6231 : FifthStrict.CornerKernel.rawCheck f6231 t6231 c6231.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6231 : StrictCut c6231 := physical c6231 f6231 t6231 check6231
theorem check6236 : FifthStrict.CornerKernel.rawCheck f6236 t6236 c6236.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6236 : StrictCut c6236 := physical c6236 f6236 t6236 check6236
theorem check6239 : FifthStrict.CornerKernel.rawCheck f6239 t6239 c6239.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6239 : StrictCut c6239 := physical c6239 f6239 t6239 check6239
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5590
  · exact area5691
  · exact area5908
  · exact area6217
  · exact area6229
  · exact area6231
  · exact area6236
  · exact area6239
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0259
