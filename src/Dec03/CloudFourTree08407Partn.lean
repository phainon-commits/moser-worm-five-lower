import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08407
def cn00 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,8842797190035550),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2690900777353872)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨4674485868956104,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2860681223101374,[4, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35059179008777721,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6612345373109690,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7513043681305578,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15337858882677465,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,8842797190035550),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2690900777353872,-1076360310941549)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨4674485868956104,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2860681223101374,[4, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35059179008777721,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6612345373109690,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7513043681305578,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15337858882677465,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn0110 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,6189958033024885),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2690900777353872,-1076360310941549)]⟩
def fn0110 : AnnotatedLeaf := [⟨⟨4674485868956104,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2860681223101374,[4, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35059179008777721,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6612345373109690,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7513043681305578,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15337858882677465,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn0110 : CornerProof.Search := .done
theorem checkn0110 : CornerKernel.rawCheck fn0110 tn0110 cn0110.box = true := by decide +kernel
theorem arean0110 : StrictCut cn0110 := physical cn0110 fn0110 tn0110 checkn0110
def cn0111 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(6189958033024885,8842797190035550),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2690900777353872,-1076360310941549)]⟩
def fn0111 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn0111 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,3) .done .done) .done))) .done))
theorem checkn0111 : CornerKernel.rawCheck fn0111 tn0111 cn0111.box = true := by decide +kernel
theorem arean0111 : StrictCut cn0111 := physical cn0111 fn0111 tn0111 checkn0111
def cn011 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,8842797190035550),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2690900777353872,-1076360310941549)]⟩
theorem splitn011 : WormCoverage.split cn011.box 2 (6189958033024885) = some (cn0110.box,cn0111.box) := by decide +kernel
theorem arean011 : StrictCut cn011 :=
  CloudFourSplit.join cn011 cn0110 cn0111 2 (6189958033024885) splitn011 arean0110 arean0111
def cn01 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,8842797190035550),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2690900777353872,-1076360310941549)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (-1359848396685640) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (-1359848396685640) splitn01 arean010 arean011
def cn0 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,8842797190035550),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-2690900777353872) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-2690900777353872) splitn0 arean00 arean01
def cn1 : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(8842797190035550,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 3 9 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨8407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 2 (8842797190035550) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (8842797190035550) splitn arean0 arean1
end FifthStrict.CloudFourTree08407
