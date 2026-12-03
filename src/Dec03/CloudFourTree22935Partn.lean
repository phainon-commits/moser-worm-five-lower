import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22935
def cn0 : Cut := ⟨22935,[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨30227080227982336,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨23980060012868096,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17850453797077504,[10, 11, 5, 0, 9, 2]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨22935,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨39455351711382641,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19674165326130524,[0, 9, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6409874124460829,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3331217379647696,[0, 9, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3074255759045010,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨112729737261236,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨22935,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨22935,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 3 (2719696793371278) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 3 (2719696793371278) splitn10 arean100 arean101
def cn11 : Cut := ⟨22935,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(0,5439393586742556),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨22935,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 4 (-1076360310941549) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 4 (-1076360310941549) splitn1 arean10 arean11
def cn : Cut := ⟨22935,[(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 1 (318340698841279812) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (318340698841279812) splitn arean0 arean1
end FifthStrict.CloudFourTree22935
