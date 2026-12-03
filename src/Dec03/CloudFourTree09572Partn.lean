import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09572
def cn00 : Cut := ⟨9572,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨1642987219271427,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11397430569657166,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16498259821430261,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4390805425464730,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6763223742846758,[2, 1, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2728986674567430,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3980124697460605,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24655775887229555,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done .done)) (.branch (0,3) .done (.branch (2,0) .done .done))))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨9572,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨1642987219271427,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11397430569657166,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16498259821430261,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4390805425464730,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6763223742846758,[2, 1, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2728986674567430,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3980124697460605,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24655775887229555,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done .done)) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨9572,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-5439393586742557) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-5439393586742557) splitn0 arean00 arean01
def cn1 : Cut := ⟨9572,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨1642987219271427,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11397430569657166,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16498259821430261,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4390805425464730,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6763223742846758,[2, 1, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2728986674567430,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3980124697460605,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24655775887229555,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨9572,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree09572
