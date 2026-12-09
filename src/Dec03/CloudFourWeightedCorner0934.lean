import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0934
def c10193 : Cut := ⟨10193,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-636397538448231),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10193 : AnnotatedLeaf := [⟨⟨4954749989856547,[9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25706890675984728,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7429488073159800,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨33966465298926859,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10193 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done)))) .done)
def c10219 : Cut := ⟨10219,[(56593902016227524,58951981266903670),(339563412097365133,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1118208479255015),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10219 : AnnotatedLeaf := [⟨⟨27068673449822191,[2, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24929364113144530,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14673050202494633,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5386506272466579,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def t10219 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,3) (.branch (0,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done) .done))
def c10630 : Cut := ⟨10630,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]⟩
def f10630 : AnnotatedLeaf := [⟨⟨24412501667537355,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16898206634053713,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7180084490403545,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23566801245933321,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10630 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done) .done))
def c11144 : Cut := ⟨11144,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11144 : AnnotatedLeaf := [⟨⟨17221607961567368,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25769560534613800,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10738994432245216,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18327431109501550,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t11144 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done) .done))
def c11148 : Cut := ⟨11148,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11148 : AnnotatedLeaf := [⟨⟨6878543137956532,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19481121848405874,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29667089676921085,[7, 12, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16030839374644443,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t11148 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done) .done) .done)
def c11345 : Cut := ⟨11345,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11345 : AnnotatedLeaf := [⟨⟨44176862515132405,[2, 7, 10, 3, 5, 12, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12602415271223484,[0, 9, 6, 2, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨1613872276342809,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13664443975229235,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t11345 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,0) (.branch (2,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)) .done)
def c11497 : Cut := ⟨11497,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11497 : AnnotatedLeaf := [⟨⟨1774085779445084,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49209194610646581,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨9901969961136131,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11172343686700138,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11497 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (0,3) .done .done) .done) .done) .done) .done))
def c12088 : Cut := ⟨12088,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12088 : AnnotatedLeaf := [⟨⟨27412267738074797,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨26355078494142227,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2134245991520494,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16156001814190416,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t12088 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done)) .done)))
def cuts : List Cut := [c10193,c10219,c10630,c11144,c11148,c11345,c11497,c12088]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10193,t10193,c10193.box),(f10219,t10219,c10219.box),(f10630,t10630,c10630.box),(f11144,t11144,c11144.box),(f11148,t11148,c11148.box),(f11345,t11345,c11345.box),(f11497,t11497,c11497.box),(f12088,t12088,c12088.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10193 : FifthStrict.CornerKernel.rawCheck f10193 t10193 c10193.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10193 : StrictCut c10193 := physical c10193 f10193 t10193 check10193
theorem check10219 : FifthStrict.CornerKernel.rawCheck f10219 t10219 c10219.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10219 : StrictCut c10219 := physical c10219 f10219 t10219 check10219
theorem check10630 : FifthStrict.CornerKernel.rawCheck f10630 t10630 c10630.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10630 : StrictCut c10630 := physical c10630 f10630 t10630 check10630
theorem check11144 : FifthStrict.CornerKernel.rawCheck f11144 t11144 c11144.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11144 : StrictCut c11144 := physical c11144 f11144 t11144 check11144
theorem check11148 : FifthStrict.CornerKernel.rawCheck f11148 t11148 c11148.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11148 : StrictCut c11148 := physical c11148 f11148 t11148 check11148
theorem check11345 : FifthStrict.CornerKernel.rawCheck f11345 t11345 c11345.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11345 : StrictCut c11345 := physical c11345 f11345 t11345 check11345
theorem check11497 : FifthStrict.CornerKernel.rawCheck f11497 t11497 c11497.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11497 : StrictCut c11497 := physical c11497 f11497 t11497 check11497
theorem check12088 : FifthStrict.CornerKernel.rawCheck f12088 t12088 c12088.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12088 : StrictCut c12088 := physical c12088 f12088 t12088 check12088
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10193
  · exact area10219
  · exact area10630
  · exact area11144
  · exact area11148
  · exact area11345
  · exact area11497
  · exact area12088
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0934
