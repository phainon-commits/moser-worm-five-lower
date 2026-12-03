import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36932
def cn0 : Cut := ⟨36932,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(10198862975142293,10878787173485113),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨523744496845441,[0, 9, 6, 7, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12853130793741257,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36146247906738187,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3407186116946570,[2, 10, 11, 5, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨19127284723656479,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (2,0) .done .done)) (.branch (0,3) (.branch (1,2) (.branch (2,2) (.branch (2,0) .done .done) .done) .done) .done))))) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36932,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨12593190157211183,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34822280194010934,[7, 3, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨8036330100513135,[0, 9, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16605793586192682,[7, 10, 11, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) (.branch (1,2) (.branch (2,2) (.branch (2,3) .done .done) .done) .done) .done))) .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36932,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-11839963420357035) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-11839963420357035) splitn arean0 arean1
end FifthStrict.CloudFourTree36932
