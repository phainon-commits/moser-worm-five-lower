import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19839
def cn000 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-11756853992833540),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn0010 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-11756853992833540,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn0010 : AnnotatedLeaf := [⟨⟨13742231290874633,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27522823607299742,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23186345287954742,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6819647995241820,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨786545856556996,[0, 9, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn0010 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn0010 : CornerKernel.rawCheck fn0010 tn0010 cn0010.box = true := by decide +kernel
theorem arean0010 : StrictCut cn0010 := physical cn0010 fn0010 tn0010 checkn0010
def cn00110 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-11756853992833540,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn00110 : AnnotatedLeaf := [⟨⟨7681450637253124,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15384343813052085,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17340445778000283,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12960396533712782,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3811956612437295,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14439347666575817,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨439652996896547,[0, 9, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn00110 : CornerProof.Search := .done
theorem checkn00110 : CornerKernel.rawCheck fn00110 tn00110 cn00110.box = true := by decide +kernel
theorem arean00110 : StrictCut cn00110 := physical cn00110 fn00110 tn00110 checkn00110
def cn00111 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-11756853992833540,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn00111 : AnnotatedLeaf := [⟨⟨13742231290874633,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27522823607299742,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23186345287954742,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6819647995241820,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨786545856556996,[0, 9, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn00111 : CornerProof.Search := .done
theorem checkn00111 : CornerKernel.rawCheck fn00111 tn00111 cn00111.box = true := by decide +kernel
theorem arean00111 : StrictCut cn00111 := physical cn00111 fn00111 tn00111 checkn00111
def cn0011 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-11756853992833540,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn0011 : WormCoverage.split cn0011.box 5 (2719696793371278) = some (cn00110.box,cn00111.box) := by decide +kernel
theorem arean0011 : StrictCut cn0011 :=
  CloudFourSplit.join cn0011 cn00110 cn00111 5 (2719696793371278) splitn0011 arean00110 arean00111
def cn001 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-11756853992833540,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn001 : WormCoverage.split cn001.box 3 (2719696793371278) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 3 (2719696793371278) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 6 (-11756853992833540) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 6 (-11756853992833540) splitn00 arean000 arean001
def cn010 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(7074237752028440,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-11756853992833540),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨10873288828269376,[0, 9, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21776930115446639,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18345771065236435,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20439264025085297,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨622340003890186,[0, 9, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(7074237752028440,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-11756853992833540,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨7681450637253124,[0, 9, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15384343813052085,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17340445778000283,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12960396533712782,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3811956612437295,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14439347666575817,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨439652996896547,[0, 9, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(7074237752028440,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 6 (-11756853992833540) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 6 (-11756853992833540) splitn01 arean010 arean011
def cn0 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (7074237752028440) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (7074237752028440) splitn0 arean00 arean01
def cn1 : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨8110508928074374,[0, 9, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16243658098015716,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18309020905139017,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13684317814694805,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15245877855072902,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨464210436931120,[0, 9, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19839,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,14148475504056880),(0,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-14902825498134690,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree19839
