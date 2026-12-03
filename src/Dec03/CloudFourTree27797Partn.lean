import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27797
def cn0 : Cut := ⟨27797,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,5305678314021330),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨2265362496300429,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31632334383423654,[0, 2, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30554128604362994,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7605768553840857,[0, 9, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨27797,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(5305678314021330,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨27797,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(5305678314021330,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨2265362496300429,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31632334383423654,[0, 2, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30554128604362994,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7605768553840857,[0, 9, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨27797,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(5305678314021330,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (2152720621883097) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (2152720621883097) splitn1 arean10 arean11
def cn : Cut := ⟨27797,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree27797
