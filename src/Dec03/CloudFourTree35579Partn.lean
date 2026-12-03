import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35579
def cn0 : Cut := ⟨35579,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35579,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5436483468749740,[0, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4473959888984498,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14226088893564927,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3274100572024503,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨44646961214604265,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35579,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35579
