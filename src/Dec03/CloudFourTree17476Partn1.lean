import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17476
def cn1000 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn1000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn1000 : CornerProof.Search := .done
theorem checkn1000 : CornerKernel.rawCheck fn1000 tn1000 cn1000.box = true := by decide +kernel
theorem arean1000 : StrictCut cn1000 := physical cn1000 fn1000 tn1000 checkn1000
def cn100100 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,8839014578456654),(-8610882487532389,-6996342021120067),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn100100 : AnnotatedLeaf := [⟨⟨13390827169210976,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1546859370233122,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨819968838492036,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25185808893232438,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8725658609419675,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13752581916731658,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4626165889096625,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4009723351511404,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn100100 : CornerProof.Search := .done
theorem checkn100100 : CornerKernel.rawCheck fn100100 tn100100 cn100100.box = true := by decide +kernel
theorem arean100100 : StrictCut cn100100 := physical cn100100 fn100100 tn100100 checkn100100
def cn100101 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,8839014578456654),(-6996342021120067,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn100101 : AnnotatedLeaf := [⟨⟨12941536395222077,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1494958943551342,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨792457137427002,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24340771359091547,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8432894177420807,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13291153500425828,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2417685762647783,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4470948169784089,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3875188592357458,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn100101 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))
theorem checkn100101 : CornerKernel.rawCheck fn100101 tn100101 cn100101.box = true := by decide +kernel
theorem arean100101 : StrictCut cn100101 := physical cn100101 fn100101 tn100101 checkn100101
def cn10010 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,8839014578456654),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn10010 : WormCoverage.split cn10010.box 4 (-6996342021120067) = some (cn100100.box,cn100101.box) := by decide +kernel
theorem arean10010 : StrictCut cn10010 :=
  CloudFourSplit.join cn10010 cn100100 cn100101 4 (-6996342021120067) splitn10010 arean100100 arean100101
def cn10011 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8839014578456654,10878787173485113),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn10011 : AnnotatedLeaf := [⟨⟨12941536395222077,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1494958943551342,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨792457137427002,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24340771359091547,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8432894177420807,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13291153500425828,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2417685762647783,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4470948169784089,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3875188592357458,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn10011 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))
theorem checkn10011 : CornerKernel.rawCheck fn10011 tn10011 cn10011.box = true := by decide +kernel
theorem arean10011 : StrictCut cn10011 := physical cn10011 fn10011 tn10011 checkn10011
def cn1001 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn1001 : WormCoverage.split cn1001.box 3 (8839014578456654) = some (cn10010.box,cn10011.box) := by decide +kernel
theorem arean1001 : StrictCut cn1001 :=
  CloudFourSplit.join cn1001 cn10010 cn10011 3 (8839014578456654) splitn1001 arean10010 arean10011
def cn100 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn100 : WormCoverage.split cn100.box 8 (-2152720621883098) = some (cn1000.box,cn1001.box) := by decide +kernel
theorem arean100 : StrictCut cn100 :=
  CloudFourSplit.join cn100 cn1000 cn1001 8 (-2152720621883098) splitn100 arean1000 arean1001
def cn1010 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn1010 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn1010 : CornerProof.Search := .done
theorem checkn1010 : CornerKernel.rawCheck fn1010 tn1010 cn1010.box = true := by decide +kernel
theorem arean1010 : StrictCut cn1010 := physical cn1010 fn1010 tn1010 checkn1010
def cn1011 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn1011 : AnnotatedLeaf := [⟨⟨13390827169210976,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1546859370233122,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨819968838492036,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25185808893232438,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8725658609419675,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13752581916731658,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4626165889096625,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4009723351511404,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn1011 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)))
theorem checkn1011 : CornerKernel.rawCheck fn1011 tn1011 cn1011.box = true := by decide +kernel
theorem arean1011 : StrictCut cn1011 := physical cn1011 fn1011 tn1011 checkn1011
def cn101 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn101 : WormCoverage.split cn101.box 8 (-2152720621883098) = some (cn1010.box,cn1011.box) := by decide +kernel
theorem arean101 : StrictCut cn101 :=
  CloudFourSplit.join cn101 cn1010 cn1011 8 (-2152720621883098) splitn101 arean1010 arean1011
def cn10 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-5381801554707744),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 5 (2719696793371278) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 5 (2719696793371278) splitn10 arean100 arean101
def cn11 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-5381801554707744,-2152720621883098),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨12941536395222077,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1494958943551342,[0, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨792457137427002,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24340771359091547,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8432894177420807,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13291153500425828,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2417685762647783,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4470948169784089,[0, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3875188592357458,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) (.branch (1,1) .done .done)))) (.branch (2,3) (.branch (2,0) .done .done) (.branch (2,0) .done .done))))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨17476,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(6799241983428195,10878787173485113),(-8610882487532389,-2152720621883098),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 4 (-5381801554707744) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 4 (-5381801554707744) splitn1 arean10 arean11
end FifthStrict.CloudFourTree17476
