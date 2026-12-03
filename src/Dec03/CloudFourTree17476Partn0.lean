import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17476
def cn0000 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn0000 : CornerProof.Search := .done
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn0001 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn0001 : AnnotatedLeaf := [⟨⟨12941536395222077,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1494958943551342,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨792457137427002,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24340771359091547,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8432894177420807,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13291153500425828,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2417685762647783,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4470948169784089,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3875188592357458,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0001 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) (.branch (0,3) .done .done) .done) (.branch (1,1) .done .done))))
theorem checkn0001 : CornerKernel.rawCheck fn0001 tn0001 cn0001.box = true := by decide +kernel
theorem arean0001 : StrictCut cn0001 := physical cn0001 fn0001 tn0001 checkn0001
def cn000 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn000 : WormCoverage.split cn000.box 8 (-2152720621883098) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 8 (-2152720621883098) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-8610882487532389,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨13390827169210976,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1546859370233122,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨819968838492036,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25185808893232438,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8725658609419675,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13752581916731658,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4626165889096625,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4009723351511404,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done .done) (.branch (1,1) .done .done))))
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-8610882487532389,-5381801554707744),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 5 (2719696793371278) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 5 (2719696793371278) splitn00 arean000 arean001
def cn01 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-5381801554707744,-2152720621883098),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨12941536395222077,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1494958943551342,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨792457137427002,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24340771359091547,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8432894177420807,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13291153500425828,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2417685762647783,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4470948169784089,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3875188592357458,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) (.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,6799241983428195),(-8610882487532389,-2152720621883098),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (-5381801554707744) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (-5381801554707744) splitn0 arean00 arean01
end FifthStrict.CloudFourTree17476
