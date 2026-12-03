import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23371
def cn0 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(207805733965835432,208247873825337209),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨28825251672080896,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11651661490236672,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨15669155719576576,[6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨867080266692608,[8, 3, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨1381712053234432,[1, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨3911243239910912,[12, 0, 2, 10, 3, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5088669833773568,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4662819762422272,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208247873825337209,208358408790212653),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨28825251672080896,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11651661490236672,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨15669155719576576,[6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨867080266692608,[8, 3, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨1381712053234432,[1, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨3911243239910912,[12, 0, 2, 10, 3, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5088669833773568,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4662819762422272,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨24760084716303483,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19475394721400512,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13268468978039700,[0, 9, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7209409335827887,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5122097556818415,[0, 9, 7, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1424498775887706,[0, 9, 7, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal)))⟩,⟨⟨797639953650233,[0, 9, 2, 8, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208247873825337209,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn10 : WormCoverage.split cn10.box 1 (208358408790212653) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 1 (208358408790212653) splitn10 arean100 arean101
def cn110 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨27425599492028611,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16309985901775968,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16011189793025840,[0, 9, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5271755883720809,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5044105630016161,[0, 9, 7, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal)))⟩,⟨⟨1064063316097089,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨930894021263458,[0, 9, 7, 2, 8, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨22655292447278693,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11348245114826232,[0, 9, 7, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal)))⟩,⟨⟨11274340045923072,[0, 9, 2, 8, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10197120310025960,[0, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8979741115886675,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7602855003987304,[0, 9, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208468943755088098,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn11 : WormCoverage.split cn11.box 1 (208579478719963542) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 1 (208579478719963542) splitn11 arean110 arean111
def cn1 : Cut := ⟨23371,[(61899580330248853,62489100142917890),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn1 : WormCoverage.split cn1.box 1 (208468943755088098) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 1 (208468943755088098) splitn1 arean10 arean11
def cn : Cut := ⟨23371,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 1 (208247873825337209) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (208247873825337209) splitn arean0 arean1
end FifthStrict.CloudFourTree23371
