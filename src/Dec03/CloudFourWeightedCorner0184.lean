import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0184
def c33127 : Cut := ⟨33127,[(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]⟩
def f33127 : AnnotatedLeaf := [⟨⟨26406555142286230,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8208433258783186,[0, 9, 7, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9966862724483680,[0, 9, 7, 3, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2438254530808315,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25037488381566522,[0, 9, 2, 10, 1, 5, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33127 : CornerProof.Search := (.branch (2,3) .done .done)
def c33143 : Cut := ⟨33143,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f33143 : AnnotatedLeaf := [⟨⟨7133482473572096,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9728313619191236,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨13314735370195792,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13988180096312970,[0, 9, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27892882478655840,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t33143 : CornerProof.Search := (.branch (0,1) .done .done)
def c33159 : Cut := ⟨33159,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-6187053094416932,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33159 : AnnotatedLeaf := [⟨⟨8422490485148630,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31509360294384313,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8213197546359391,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11721218967123554,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12191326744912046,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33159 : CornerProof.Search := (.branch (2,0) .done .done)
def c33161 : Cut := ⟨33161,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33161 : AnnotatedLeaf := [⟨⟨14424048052345762,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4116428558228802,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨29270634126389909,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3666036673527202,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20580446627436259,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33161 : CornerProof.Search := (.branch (2,0) .done .done)
def c33190 : Cut := ⟨33190,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,-538180155470775)]⟩
def f33190 : AnnotatedLeaf := [⟨⟨14424048052345762,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4116428558228802,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29270634126389909,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3666036673527202,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20580446627436259,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33190 : CornerProof.Search := (.branch (0,1) .done .done)
def c33252 : Cut := ⟨33252,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33252 : AnnotatedLeaf := [⟨⟨1428139720427189,[0, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨1506479727858908,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨27983237053194184,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11583025351452985,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29556712184994668,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33252 : CornerProof.Search := (.branch (2,1) .done .done)
def c33305 : Cut := ⟨33305,[(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f33305 : AnnotatedLeaf := [⟨⟨6842401701197142,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6001389996020574,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43264284100200794,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12707479842309322,[4, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3242038398200101,[0, 9, 7, 3, 5, 6, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t33305 : CornerProof.Search := (.branch (1,3) .done .done)
def c33392 : Cut := ⟨33392,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f33392 : AnnotatedLeaf := [⟨⟨592822437836051,[2, 7, 1, 11, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2515017341621732,[2, 7, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8183778464752733,[2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15896297238078469,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44869678555638949,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33392 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c33127,c33143,c33159,c33161,c33190,c33252,c33305,c33392]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33127,t33127,c33127.box),(f33143,t33143,c33143.box),(f33159,t33159,c33159.box),(f33161,t33161,c33161.box),(f33190,t33190,c33190.box),(f33252,t33252,c33252.box),(f33305,t33305,c33305.box),(f33392,t33392,c33392.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33127 : FifthStrict.CornerKernel.rawCheck f33127 t33127 c33127.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33127 : StrictCut c33127 := physical c33127 f33127 t33127 check33127
theorem check33143 : FifthStrict.CornerKernel.rawCheck f33143 t33143 c33143.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33143 : StrictCut c33143 := physical c33143 f33143 t33143 check33143
theorem check33159 : FifthStrict.CornerKernel.rawCheck f33159 t33159 c33159.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33159 : StrictCut c33159 := physical c33159 f33159 t33159 check33159
theorem check33161 : FifthStrict.CornerKernel.rawCheck f33161 t33161 c33161.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33161 : StrictCut c33161 := physical c33161 f33161 t33161 check33161
theorem check33190 : FifthStrict.CornerKernel.rawCheck f33190 t33190 c33190.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33190 : StrictCut c33190 := physical c33190 f33190 t33190 check33190
theorem check33252 : FifthStrict.CornerKernel.rawCheck f33252 t33252 c33252.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33252 : StrictCut c33252 := physical c33252 f33252 t33252 check33252
theorem check33305 : FifthStrict.CornerKernel.rawCheck f33305 t33305 c33305.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33305 : StrictCut c33305 := physical c33305 f33305 t33305 check33305
theorem check33392 : FifthStrict.CornerKernel.rawCheck f33392 t33392 c33392.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33392 : StrictCut c33392 := physical c33392 f33392 t33392 check33392
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33127
  · exact area33143
  · exact area33159
  · exact area33161
  · exact area33190
  · exact area33252
  · exact area33305
  · exact area33392
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0184
