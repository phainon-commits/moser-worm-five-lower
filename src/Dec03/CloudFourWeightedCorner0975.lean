import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0975
def c20397 : Cut := ⟨20397,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]⟩
def f20397 : AnnotatedLeaf := [⟨⟨2215326565426258,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3204067075803101,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16348497119421683,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8937050682541910,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13442092470599481,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1713734950364934,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9187638027453021,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17009187146317545,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t20397 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) (.branch (2,0) (.branch (0,0) .done .done) .done)) .done)
def c26571 : Cut := ⟨26571,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f26571 : AnnotatedLeaf := [⟨⟨9521569563529001,[4, 0, 9, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨13082468727311683,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11490635770508533,[4, 0, 9, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨235868860752922,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18248229293245138,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12360163044387524,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2732687336424435,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨4385971441768695,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.rotate 7 .terminal)⟩]
def t26571 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done))
def c5741 : Cut := ⟨5741,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5741 : AnnotatedLeaf := [⟨⟨3461638603016337,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5203516727596695,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2769259519760039,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17276575944257696,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7340488657899645,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14631838720409035,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9169595238251488,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7935703768145726,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4268976858591270,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t5741 : CornerProof.Search := (.branch (0,0) (.branch (2,3) (.branch (2,0) .done .done) (.branch (2,0) .done .done)) (.branch (1,3) (.branch (0,3) .done .done) .done))
def c7224 : Cut := ⟨7224,[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7224 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩]
def t7224 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (2,3) (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done) .done) .done)) .done)
def c13011 : Cut := ⟨13011,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f13011 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t13011 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) .done .done)))))) .done)
def c20215 : Cut := ⟨20215,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-1359848396685640,0),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20215 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t20215 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done) .done) .done))
def c25984 : Cut := ⟨25984,[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f25984 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t25984 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,3) .done (.branch (1,1) (.branch (2,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)) .done) .done)
def c30226 : Cut := ⟨30226,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f30226 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩]
def t30226 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)) .done)))
def cuts : List Cut := [c20397,c26571,c5741,c7224,c13011,c20215,c25984,c30226]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20397,t20397,c20397.box),(f26571,t26571,c26571.box),(f5741,t5741,c5741.box),(f7224,t7224,c7224.box),(f13011,t13011,c13011.box),(f20215,t20215,c20215.box),(f25984,t25984,c25984.box),(f30226,t30226,c30226.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20397 : FifthStrict.CornerKernel.rawCheck f20397 t20397 c20397.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20397 : StrictCut c20397 := physical c20397 f20397 t20397 check20397
theorem check26571 : FifthStrict.CornerKernel.rawCheck f26571 t26571 c26571.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26571 : StrictCut c26571 := physical c26571 f26571 t26571 check26571
theorem check5741 : FifthStrict.CornerKernel.rawCheck f5741 t5741 c5741.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5741 : StrictCut c5741 := physical c5741 f5741 t5741 check5741
theorem check7224 : FifthStrict.CornerKernel.rawCheck f7224 t7224 c7224.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7224 : StrictCut c7224 := physical c7224 f7224 t7224 check7224
theorem check13011 : FifthStrict.CornerKernel.rawCheck f13011 t13011 c13011.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13011 : StrictCut c13011 := physical c13011 f13011 t13011 check13011
theorem check20215 : FifthStrict.CornerKernel.rawCheck f20215 t20215 c20215.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20215 : StrictCut c20215 := physical c20215 f20215 t20215 check20215
theorem check25984 : FifthStrict.CornerKernel.rawCheck f25984 t25984 c25984.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25984 : StrictCut c25984 := physical c25984 f25984 t25984 check25984
theorem check30226 : FifthStrict.CornerKernel.rawCheck f30226 t30226 c30226.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30226 : StrictCut c30226 := physical c30226 f30226 t30226 check30226
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20397
  · exact area26571
  · exact area5741
  · exact area7224
  · exact area13011
  · exact area20215
  · exact area25984
  · exact area30226
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0975
