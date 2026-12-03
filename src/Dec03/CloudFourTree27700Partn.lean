import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27700
def cn0 : Cut := ⟨27700,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨19252760426384867,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨33439771261692856,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7504221294470600,[0, 7, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5232754850173750,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6628086205205861,[8, 5, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨27700,[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨18460844178056549,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32064306257400513,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2963916771949143,[0, 8, 5, 10, 1, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7195553101311220,[0, 7, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5017517995946217,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6355455733264291,[8, 5, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨27700,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨18460844178056549,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32064306257400513,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2963916771949143,[0, 8, 5, 10, 1, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7195553101311220,[0, 7, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5017517995946217,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6355455733264291,[8, 5, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨27700,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
theorem splitn10 : WormCoverage.split cn10.box 1 (155633230544625685) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 1 (155633230544625685) splitn10 arean100 arean101
def cn11 : Cut := ⟨27700,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨19252760426384867,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨33439771261692856,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7504221294470600,[0, 7, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5232754850173750,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6628086205205861,[8, 5, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨27700,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-15069044353181680) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-15069044353181680) splitn1 arean10 arean11
def cn : Cut := ⟨27700,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree27700
