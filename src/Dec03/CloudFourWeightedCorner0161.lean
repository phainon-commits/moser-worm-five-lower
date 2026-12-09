import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0161
def c18047 : Cut := ⟨18047,[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f18047 : AnnotatedLeaf := [⟨⟨4051738993180012,[9, 2, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13070370473445497,[9, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨17508425216242401,[9, 8, 1, 11, 6, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13703750311913015,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23723309043147008,[2, 3, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t18047 : CornerProof.Search := (.branch (1,3) .done .done)
def c18082 : Cut := ⟨18082,[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4656526018045309),(0,5439393586742556),(-1076360310941549,0)]⟩
def f18082 : AnnotatedLeaf := [⟨⟨4755087187803921,[0, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13486133783845087,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23356199524644986,[0, 2, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15767054088893695,[0, 8, 2, 5, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14693119452740245,[0, 2, 10, 3, 7]⟩,.terminal⟩]
def t18082 : CornerProof.Search := (.branch (1,0) .done .done)
def c18144 : Cut := ⟨18144,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,10611356628042660),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f18144 : AnnotatedLeaf := [⟨⟨17646509760158035,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2324317063115543,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4574699143638095,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16583988038093877,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30928080032922383,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩]
def t18144 : CornerProof.Search := (.branch (1,3) .done .done)
def c18303 : Cut := ⟨18303,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f18303 : AnnotatedLeaf := [⟨⟨1752500565110552,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5928908775459779,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17728755271457854,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29742540475710223,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16904888950189526,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t18303 : CornerProof.Search := (.branch (2,3) .done .done)
def c18437 : Cut := ⟨18437,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18437 : AnnotatedLeaf := [⟨⟨2446069176881728,[0, 9, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23245680253040591,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14815786481777929,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3706810171217151,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27843247955010534,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18437 : CornerProof.Search := (.branch (1,3) .done .done)
def c18438 : Cut := ⟨18438,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18438 : AnnotatedLeaf := [⟨⟨2446069176881728,[0, 9, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23245680253040591,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14815786481777929,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3706810171217151,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27843247955010534,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18438 : CornerProof.Search := (.branch (1,3) .done .done)
def c18439 : Cut := ⟨18439,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-5381801554707744,-4843621399236970),(-4079545190056918,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f18439 : AnnotatedLeaf := [⟨⟨9057365472537186,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25684432799565736,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11814281240965069,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12569652208993566,[2, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨12931862315866377,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t18439 : CornerProof.Search := (.branch (2,0) .done .done)
def c18465 : Cut := ⟨18465,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18465 : AnnotatedLeaf := [⟨⟨468993119337542,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨20614708242823882,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨14915949116648085,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31210738740577156,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨4847204818541269,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t18465 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c18047,c18082,c18144,c18303,c18437,c18438,c18439,c18465]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18047,t18047,c18047.box),(f18082,t18082,c18082.box),(f18144,t18144,c18144.box),(f18303,t18303,c18303.box),(f18437,t18437,c18437.box),(f18438,t18438,c18438.box),(f18439,t18439,c18439.box),(f18465,t18465,c18465.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18047 : FifthStrict.CornerKernel.rawCheck f18047 t18047 c18047.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18047 : StrictCut c18047 := physical c18047 f18047 t18047 check18047
theorem check18082 : FifthStrict.CornerKernel.rawCheck f18082 t18082 c18082.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18082 : StrictCut c18082 := physical c18082 f18082 t18082 check18082
theorem check18144 : FifthStrict.CornerKernel.rawCheck f18144 t18144 c18144.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18144 : StrictCut c18144 := physical c18144 f18144 t18144 check18144
theorem check18303 : FifthStrict.CornerKernel.rawCheck f18303 t18303 c18303.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18303 : StrictCut c18303 := physical c18303 f18303 t18303 check18303
theorem check18437 : FifthStrict.CornerKernel.rawCheck f18437 t18437 c18437.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18437 : StrictCut c18437 := physical c18437 f18437 t18437 check18437
theorem check18438 : FifthStrict.CornerKernel.rawCheck f18438 t18438 c18438.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18438 : StrictCut c18438 := physical c18438 f18438 t18438 check18438
theorem check18439 : FifthStrict.CornerKernel.rawCheck f18439 t18439 c18439.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18439 : StrictCut c18439 := physical c18439 f18439 t18439 check18439
theorem check18465 : FifthStrict.CornerKernel.rawCheck f18465 t18465 c18465.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18465 : StrictCut c18465 := physical c18465 f18465 t18465 check18465
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18047
  · exact area18082
  · exact area18144
  · exact area18303
  · exact area18437
  · exact area18438
  · exact area18439
  · exact area18465
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0161
