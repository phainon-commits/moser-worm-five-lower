import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0958
def c29655 : Cut := ⟨29655,[(56593902016227524,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29655 : AnnotatedLeaf := [⟨⟨22516566568631728,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨34041623531236239,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7887412137715793,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5104568176212535,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2507423624131639,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29655 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)) .done)
def c29681 : Cut := ⟨29681,[(61310060517579817,63668139768255964),(325414936593308252,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]⟩
def f29681 : AnnotatedLeaf := [⟨⟨6432198872431278,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13201396556880948,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27634118181829729,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14354696004721824,[0, 9, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10435184422064154,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29681 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)) .done) .done)
def c29772 : Cut := ⟨29772,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f29772 : AnnotatedLeaf := [⟨⟨10726043005739578,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17396958586052232,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17942531850125724,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17400058791975019,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8592001804035380,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t29772 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) (.branch (0,0) (.branch (2,0) .done .done) .done))))
def c29934 : Cut := ⟨29934,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1122157235408294)]⟩
def f29934 : AnnotatedLeaf := [⟨⟨2095667292421310,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35547185317404698,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨14182262960467901,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3054522924477240,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17177955543156785,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t29934 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (0,0) .done .done)))) .done))
def c30582 : Cut := ⟨30582,[(63668139768255964,66026219018932111),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f30582 : AnnotatedLeaf := [⟨⟨12283613524052459,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4581452885754488,[5, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25687770409579546,[2, 10, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21516569437087062,[0, 9, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7988187781454379,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30582 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (0,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done) .done))
def c30651 : Cut := ⟨30651,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30651 : AnnotatedLeaf := [⟨⟨5544365792700317,[4, 0, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13356405470879656,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨9515799479628820,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21136307894463643,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22504715400255498,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t30651 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (0,3) .done .done) (.branch (2,2) (.branch (0,3) .done .done) .done))) .done)
def c30740 : Cut := ⟨30740,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30740 : AnnotatedLeaf := [⟨⟨6475618106035355,[7, 0, 8, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨30940459599635693,[9, 8, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3224668269880951,[9, 1, 4, 7, 12]⟩,.terminal⟩,⟨⟨4787026356073263,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26629821706302672,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t30740 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) (.branch (0,3) (.branch (2,3) .done .done) .done) .done) .done) .done))
def c30827 : Cut := ⟨30827,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(8610882487532388,14121087792511958),(0,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30827 : AnnotatedLeaf := [⟨⟨13465661271164528,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17026661888478615,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 3 5 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26631968203339500,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10500263793644813,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨4433038881300479,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩]
def t30827 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (1,2) (.branch (2,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done) .done) .done)
def cuts : List Cut := [c29655,c29681,c29772,c29934,c30582,c30651,c30740,c30827]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29655,t29655,c29655.box),(f29681,t29681,c29681.box),(f29772,t29772,c29772.box),(f29934,t29934,c29934.box),(f30582,t30582,c30582.box),(f30651,t30651,c30651.box),(f30740,t30740,c30740.box),(f30827,t30827,c30827.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29655 : FifthStrict.CornerKernel.rawCheck f29655 t29655 c29655.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29655 : StrictCut c29655 := physical c29655 f29655 t29655 check29655
theorem check29681 : FifthStrict.CornerKernel.rawCheck f29681 t29681 c29681.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29681 : StrictCut c29681 := physical c29681 f29681 t29681 check29681
theorem check29772 : FifthStrict.CornerKernel.rawCheck f29772 t29772 c29772.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29772 : StrictCut c29772 := physical c29772 f29772 t29772 check29772
theorem check29934 : FifthStrict.CornerKernel.rawCheck f29934 t29934 c29934.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29934 : StrictCut c29934 := physical c29934 f29934 t29934 check29934
theorem check30582 : FifthStrict.CornerKernel.rawCheck f30582 t30582 c30582.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30582 : StrictCut c30582 := physical c30582 f30582 t30582 check30582
theorem check30651 : FifthStrict.CornerKernel.rawCheck f30651 t30651 c30651.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30651 : StrictCut c30651 := physical c30651 f30651 t30651 check30651
theorem check30740 : FifthStrict.CornerKernel.rawCheck f30740 t30740 c30740.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30740 : StrictCut c30740 := physical c30740 f30740 t30740 check30740
theorem check30827 : FifthStrict.CornerKernel.rawCheck f30827 t30827 c30827.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30827 : StrictCut c30827 := physical c30827 f30827 t30827 check30827
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29655
  · exact area29681
  · exact area29772
  · exact area29934
  · exact area30582
  · exact area30651
  · exact area30740
  · exact area30827
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0958
