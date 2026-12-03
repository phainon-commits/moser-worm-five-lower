import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree04741
def cn00 : Cut := ⟨4741,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨5506074886125645,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨766898956573196,[2, 10, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨435125041367267,[2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47553704414507146,[2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12759896481715133,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5035894257639546,[4, 7, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)))) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨4741,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨5565305660635067,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨439805833717834,[2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48065256255249596,[2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12897159153746068,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5090067134579369,[4, 7, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨4741,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (7074237752028440) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (7074237752028440) splitn0 arean00 arean01
def cn1 : Cut := ⟨4741,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5565305660635067,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨439805833717834,[2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨48065256255249596,[2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12897159153746068,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5090067134579369,[4, 7, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨4741,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 8 (4305441243766194) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (4305441243766194) splitn arean0 arean1
end FifthStrict.CloudFourTree04741
