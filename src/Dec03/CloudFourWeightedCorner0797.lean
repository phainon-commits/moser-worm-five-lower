import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0797
def c9913 : Cut := ⟨9913,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f9913 : AnnotatedLeaf := [⟨⟨45949383852153332,[0, 2, 10, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26108210185774603,[2, 5, 10, 3, 7, 0, 9]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t9913 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done)
def c10070 : Cut := ⟨10070,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f10070 : AnnotatedLeaf := [⟨⟨26725703774714954,[7, 0, 9, 8, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨45331890263212981,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10070 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)))
def c10593 : Cut := ⟨10593,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10593 : AnnotatedLeaf := [⟨⟨43634357246694693,[0, 8, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28423236791233242,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩]
def t10593 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c10612 : Cut := ⟨10612,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f10612 : AnnotatedLeaf := [⟨⟨4087161353487553,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨67970432684440382,[0, 9, 6, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t10612 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)))
def c11595 : Cut := ⟨11595,[(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11595 : AnnotatedLeaf := [⟨⟨24730549259929179,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨47327044777998756,[0, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t11595 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done)
def c12063 : Cut := ⟨12063,[(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def f12063 : AnnotatedLeaf := [⟨⟨31170453820919486,[0, 6, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨40887140217008449,[0, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t12063 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))) .done)
def c12111 : Cut := ⟨12111,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12111 : AnnotatedLeaf := [⟨⟨9046795983528743,[2, 1, 3, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨63010798054399192,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12111 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)))
def c12297 : Cut := ⟨12297,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12297 : AnnotatedLeaf := [⟨⟨20340269206382579,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨51717324831545356,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.rotate 9 .terminal)⟩]
def t12297 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))) .done)
def cuts : List Cut := [c9913,c10070,c10593,c10612,c11595,c12063,c12111,c12297]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9913,t9913,c9913.box),(f10070,t10070,c10070.box),(f10593,t10593,c10593.box),(f10612,t10612,c10612.box),(f11595,t11595,c11595.box),(f12063,t12063,c12063.box),(f12111,t12111,c12111.box),(f12297,t12297,c12297.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9913 : FifthStrict.CornerKernel.rawCheck f9913 t9913 c9913.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9913 : StrictCut c9913 := physical c9913 f9913 t9913 check9913
theorem check10070 : FifthStrict.CornerKernel.rawCheck f10070 t10070 c10070.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10070 : StrictCut c10070 := physical c10070 f10070 t10070 check10070
theorem check10593 : FifthStrict.CornerKernel.rawCheck f10593 t10593 c10593.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10593 : StrictCut c10593 := physical c10593 f10593 t10593 check10593
theorem check10612 : FifthStrict.CornerKernel.rawCheck f10612 t10612 c10612.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10612 : StrictCut c10612 := physical c10612 f10612 t10612 check10612
theorem check11595 : FifthStrict.CornerKernel.rawCheck f11595 t11595 c11595.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11595 : StrictCut c11595 := physical c11595 f11595 t11595 check11595
theorem check12063 : FifthStrict.CornerKernel.rawCheck f12063 t12063 c12063.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12063 : StrictCut c12063 := physical c12063 f12063 t12063 check12063
theorem check12111 : FifthStrict.CornerKernel.rawCheck f12111 t12111 c12111.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12111 : StrictCut c12111 := physical c12111 f12111 t12111 check12111
theorem check12297 : FifthStrict.CornerKernel.rawCheck f12297 t12297 c12297.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12297 : StrictCut c12297 := physical c12297 f12297 t12297 check12297
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9913
  · exact area10070
  · exact area10593
  · exact area10612
  · exact area11595
  · exact area12063
  · exact area12111
  · exact area12297
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0797
