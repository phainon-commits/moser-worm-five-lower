import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0250
def c31451 : Cut := ⟨31451,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-6478479945440165),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f31451 : AnnotatedLeaf := [⟨⟨22159280733982490,[0, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49898313303945445,[0, 2, 7, 10, 11, 4]⟩,.terminal⟩]
def t31451 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c31729 : Cut := ⟨31729,[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]⟩
def f31729 : AnnotatedLeaf := [⟨⟨15339239722352014,[4, 0, 9, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨56718354315575921,[8, 0, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t31729 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c31826 : Cut := ⟨31826,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31826 : AnnotatedLeaf := [⟨⟨29001948334544035,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43055645703383900,[2, 7, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31826 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c31875 : Cut := ⟨31875,[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31875 : AnnotatedLeaf := [⟨⟨44857244657499735,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨27200349380428200,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t31875 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c31900 : Cut := ⟨31900,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f31900 : AnnotatedLeaf := [⟨⟨51197592356897014,[0, 6, 2, 10, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20860001681030921,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31900 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c31905 : Cut := ⟨31905,[(63668139768255964,66026219018932111),(339563412097365133,340447691816368688),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31905 : AnnotatedLeaf := [⟨⟨26345827307874074,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨45711766730053861,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31905 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c32061 : Cut := ⟨32061,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32061 : AnnotatedLeaf := [⟨⟨28922545982003415,[0, 9, 2, 7, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨43135048055924520,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t32061 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c32262 : Cut := ⟨32262,[(61310060517579817,66026219018932111),(7074237752028440,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6047338463608972,-1166691710827495),(-6799241983428197,-5439393586742557),(4305441243766194,6430498234722191)]⟩
def f32262 : AnnotatedLeaf := [⟨⟨45727735125238230,[4, 0, 2, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26329858912689705,[4, 5, 6, 1, 10]⟩,.terminal⟩]
def t32262 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c31451,c31729,c31826,c31875,c31900,c31905,c32061,c32262]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31451,t31451,c31451.box),(f31729,t31729,c31729.box),(f31826,t31826,c31826.box),(f31875,t31875,c31875.box),(f31900,t31900,c31900.box),(f31905,t31905,c31905.box),(f32061,t32061,c32061.box),(f32262,t32262,c32262.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31451 : FifthStrict.CornerKernel.rawCheck f31451 t31451 c31451.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31451 : StrictCut c31451 := physical c31451 f31451 t31451 check31451
theorem check31729 : FifthStrict.CornerKernel.rawCheck f31729 t31729 c31729.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31729 : StrictCut c31729 := physical c31729 f31729 t31729 check31729
theorem check31826 : FifthStrict.CornerKernel.rawCheck f31826 t31826 c31826.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31826 : StrictCut c31826 := physical c31826 f31826 t31826 check31826
theorem check31875 : FifthStrict.CornerKernel.rawCheck f31875 t31875 c31875.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31875 : StrictCut c31875 := physical c31875 f31875 t31875 check31875
theorem check31900 : FifthStrict.CornerKernel.rawCheck f31900 t31900 c31900.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31900 : StrictCut c31900 := physical c31900 f31900 t31900 check31900
theorem check31905 : FifthStrict.CornerKernel.rawCheck f31905 t31905 c31905.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31905 : StrictCut c31905 := physical c31905 f31905 t31905 check31905
theorem check32061 : FifthStrict.CornerKernel.rawCheck f32061 t32061 c32061.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32061 : StrictCut c32061 := physical c32061 f32061 t32061 check32061
theorem check32262 : FifthStrict.CornerKernel.rawCheck f32262 t32262 c32262.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32262 : StrictCut c32262 := physical c32262 f32262 t32262 check32262
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31451
  · exact area31729
  · exact area31826
  · exact area31875
  · exact area31900
  · exact area31905
  · exact area32061
  · exact area32262
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0250
