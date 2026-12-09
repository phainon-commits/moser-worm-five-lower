import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0663
def c34228 : Cut := ⟨34228,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f34228 : AnnotatedLeaf := [⟨⟨31509573215535822,[4, 0, 9, 10, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨40548020822392113,[4, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34228 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)
def c34255 : Cut := ⟨34255,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-5943381693266394,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6105475971630653)]⟩
def f34255 : AnnotatedLeaf := [⟨⟨30906533875556320,[4, 0, 5, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41151060162371615,[11, 5, 1, 9, 10]⟩,.terminal⟩]
def t34255 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c34416 : Cut := ⟨34416,[(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f34416 : AnnotatedLeaf := [⟨⟨24526609695555214,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨47530984342372721,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34416 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done)))
def c34422 : Cut := ⟨34422,[(14148475504056880,18864634005409174),(155633230544625685,156517510263629240),(7074237752028440,10611356628042660),(0,679924198342819),(0,2152720621883097),(-6119317785085377,-5779355685913967),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f34422 : AnnotatedLeaf := [⟨⟨32241577634444704,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39816016403483231,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34422 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))
def c34699 : Cut := ⟨34699,[(61310060517579817,63668139768255964),(337573782729607133,337794852659358022),(3537118876014220,5305678314021330),(4419507289228326,4759469388399736),(-6054526749046212,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f34699 : AnnotatedLeaf := [⟨⟨50736327053763076,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21321266984164859,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t34699 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,3) .done .done))))
def c34734 : Cut := ⟨34734,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(0,538180155470774)]⟩
def f34734 : AnnotatedLeaf := [⟨⟨27580809729953570,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44476784307974365,[0, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t34734 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
def c34870 : Cut := ⟨34870,[(62489100142917890,63668139768255964),(346637649849393573,350174768725407793),(7074237752028440,7958517471031995),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-1359848396685640,-1019886297514230),(-2152720621883098,-1614540466412324)]⟩
def f34870 : AnnotatedLeaf := [⟨⟨34117921786740893,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨37939672251187042,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t34870 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)))
def c35221 : Cut := ⟨35221,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(0,169981049585704),(-8610882487532389,-8072702332061615),(-3569602041299804,-3399620991714099),(-9687242798473938,-9149062643003164),(0,169981049585704),(-2690900777353873,-2152720621883098)]⟩
def f35221 : AnnotatedLeaf := [⟨⟨6707145280574711,[6, 2, 1, 11, 5, 0, 9]⟩,.terminal⟩,⟨⟨65350448757353224,[0, 9, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩]
def t35221 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c34228,c34255,c34416,c34422,c34699,c34734,c34870,c35221]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34228,t34228,c34228.box),(f34255,t34255,c34255.box),(f34416,t34416,c34416.box),(f34422,t34422,c34422.box),(f34699,t34699,c34699.box),(f34734,t34734,c34734.box),(f34870,t34870,c34870.box),(f35221,t35221,c35221.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34228 : FifthStrict.CornerKernel.rawCheck f34228 t34228 c34228.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34228 : StrictCut c34228 := physical c34228 f34228 t34228 check34228
theorem check34255 : FifthStrict.CornerKernel.rawCheck f34255 t34255 c34255.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34255 : StrictCut c34255 := physical c34255 f34255 t34255 check34255
theorem check34416 : FifthStrict.CornerKernel.rawCheck f34416 t34416 c34416.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34416 : StrictCut c34416 := physical c34416 f34416 t34416 check34416
theorem check34422 : FifthStrict.CornerKernel.rawCheck f34422 t34422 c34422.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34422 : StrictCut c34422 := physical c34422 f34422 t34422 check34422
theorem check34699 : FifthStrict.CornerKernel.rawCheck f34699 t34699 c34699.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34699 : StrictCut c34699 := physical c34699 f34699 t34699 check34699
theorem check34734 : FifthStrict.CornerKernel.rawCheck f34734 t34734 c34734.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34734 : StrictCut c34734 := physical c34734 f34734 t34734 check34734
theorem check34870 : FifthStrict.CornerKernel.rawCheck f34870 t34870 c34870.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34870 : StrictCut c34870 := physical c34870 f34870 t34870 check34870
theorem check35221 : FifthStrict.CornerKernel.rawCheck f35221 t35221 c35221.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35221 : StrictCut c35221 := physical c35221 f35221 t35221 check35221
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34228
  · exact area34255
  · exact area34416
  · exact area34422
  · exact area34699
  · exact area34734
  · exact area34870
  · exact area35221
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0663
