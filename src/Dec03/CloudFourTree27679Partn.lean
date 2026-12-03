import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27679
def cn0 : Cut := ⟨27679,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨6744153117379715,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨28824993373563558,[2, 3, 1, 4, 12, 0]⟩,(.rotate 2 .terminal)⟩,⟨⟨4318323624052377,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨15396240650546694,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨810306162947861,[4, 0, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9939241021137068,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6024336088300660,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (1,2) (.branch (2,0) .done .done) .done)) (.branch (1,2) (.branch (2,2) (.branch (1,1) .done .done) .done) .done)) .done)) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨27679,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨16494311370868992,[9, 2, 5, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨51511867359584000,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨4051415307474944,[9, 2, 1, 6, 4, 12]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨27679,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨6744153117379715,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨28824993373563558,[2, 3, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨4318323624052377,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨15396240650546694,[2, 3, 1, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨810306162947861,[4, 0, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9939241021137068,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6024336088300660,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (1,2) (.branch (2,2) (.branch (2,0) .done .done) .done) .done)) (.branch (1,2) (.branch (2,2) (.branch (1,1) .done .done) .done) .done)) .done)) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨27679,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-5439393586742557) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-5439393586742557) splitn1 arean10 arean11
def cn : Cut := ⟨27679,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-10878787173485114) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-10878787173485114) splitn arean0 arean1
end FifthStrict.CloudFourTree27679
