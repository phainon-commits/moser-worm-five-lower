import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0723
def c31165 : Cut := ⟨31165,[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-249098779133474),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31165 : AnnotatedLeaf := [⟨⟨20536686318226954,[9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13221905576094627,[9, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10483031662876471,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27815970480729882,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31165 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done) .done)
def c31194 : Cut := ⟨31194,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-1359848396685640),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31194 : AnnotatedLeaf := [⟨⟨17215888101810231,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨17089947712448185,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16592007760079922,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21159750463589596,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩]
def t31194 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))
def c31196 : Cut := ⟨31196,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3767261088295421),(-4759469388399738,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f31196 : AnnotatedLeaf := [⟨⟨4461346423320941,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50525652770477544,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11416812261013517,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5653782583115931,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31196 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c31198 : Cut := ⟨31198,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-538180155470775,0)]⟩
def f31198 : AnnotatedLeaf := [⟨⟨11567749501804914,[2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22081064089151765,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25779840270979251,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12628940175992004,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31198 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done)
def c31215 : Cut := ⟨31215,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31215 : AnnotatedLeaf := [⟨⟨42120706202961942,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6111012805098933,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18641960706037255,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5183914323829805,[0, 9, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31215 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done)
def c31217 : Cut := ⟨31217,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31217 : AnnotatedLeaf := [⟨⟨31372968198825601,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6444971572500488,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18046281166551318,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16193373100050527,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31217 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)
def c31233 : Cut := ⟨31233,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31233 : AnnotatedLeaf := [⟨⟨11449103286514546,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33082324168516224,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22537735576550596,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4988431006346567,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31233 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done)))
def c31236 : Cut := ⟨31236,[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31236 : AnnotatedLeaf := [⟨⟨17455207368396066,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34969192692709623,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨9088627938883552,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨10544566037938693,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31236 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def cuts : List Cut := [c31165,c31194,c31196,c31198,c31215,c31217,c31233,c31236]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31165,t31165,c31165.box),(f31194,t31194,c31194.box),(f31196,t31196,c31196.box),(f31198,t31198,c31198.box),(f31215,t31215,c31215.box),(f31217,t31217,c31217.box),(f31233,t31233,c31233.box),(f31236,t31236,c31236.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31165 : FifthStrict.CornerKernel.rawCheck f31165 t31165 c31165.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31165 : StrictCut c31165 := physical c31165 f31165 t31165 check31165
theorem check31194 : FifthStrict.CornerKernel.rawCheck f31194 t31194 c31194.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31194 : StrictCut c31194 := physical c31194 f31194 t31194 check31194
theorem check31196 : FifthStrict.CornerKernel.rawCheck f31196 t31196 c31196.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31196 : StrictCut c31196 := physical c31196 f31196 t31196 check31196
theorem check31198 : FifthStrict.CornerKernel.rawCheck f31198 t31198 c31198.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31198 : StrictCut c31198 := physical c31198 f31198 t31198 check31198
theorem check31215 : FifthStrict.CornerKernel.rawCheck f31215 t31215 c31215.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31215 : StrictCut c31215 := physical c31215 f31215 t31215 check31215
theorem check31217 : FifthStrict.CornerKernel.rawCheck f31217 t31217 c31217.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31217 : StrictCut c31217 := physical c31217 f31217 t31217 check31217
theorem check31233 : FifthStrict.CornerKernel.rawCheck f31233 t31233 c31233.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31233 : StrictCut c31233 := physical c31233 f31233 t31233 check31233
theorem check31236 : FifthStrict.CornerKernel.rawCheck f31236 t31236 c31236.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31236 : StrictCut c31236 := physical c31236 f31236 t31236 check31236
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31165
  · exact area31194
  · exact area31196
  · exact area31198
  · exact area31215
  · exact area31217
  · exact area31233
  · exact area31236
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0723
