import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37612
def cn000 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5099431487571146),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨20112592984350464,[12, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5592444635042048,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14813076376205312,[4, 12, 0, 9, 8, 2, 5, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4712145579653632,[7, 12, 0, 9, 8, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11635482431142144,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15191852031534336,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn0010 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5099431487571146,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def fn0010 : AnnotatedLeaf := [⟨⟨27586845881127599,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19625409991931216,[0, 9, 2, 5, 10, 3, 1, 11, 7, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12270589279736450,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6553941091233961,[0, 9, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4318661484535946,[0, 9, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1702146309362764,[0, 9, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn0010 : CornerProof.Search := .done
theorem checkn0010 : CornerKernel.rawCheck fn0010 tn0010 cn0010.box = true := by decide +kernel
theorem arean0010 : StrictCut cn0010 := physical cn0010 fn0010 tn0010 checkn0010
def cn0011 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨33192401762345709,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21000752045327032,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6607841145864635,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5672275072118663,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3907311854701720,[0, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨1061174213820265,[0, 8, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨615837943749912,[0, 9, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn0011 : CornerProof.Search := .done
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
def cn001 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
theorem splitn001 : WormCoverage.split cn001.box 4 (-6996342021120067) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 4 (-6996342021120067) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
theorem splitn00 : WormCoverage.split cn00.box 5 (5099431487571146) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 5 (5099431487571146) splitn00 arean000 arean001
def cn01 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(3059658892542687,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨20112592984350464,[12, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5592444635042048,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14813076376205312,[4, 12, 0, 9, 8, 2, 5, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4712145579653632,[7, 12, 0, 9, 8, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11635482431142144,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15191852031534336,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (3059658892542687) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (3059658892542687) splitn0 arean00 arean01
def cn1 : Cut := ⟨37612,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨20112592984350464,[12, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5592444635042048,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14813076376205312,[4, 12, 0, 9, 8, 2, 5, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4712145579653632,[7, 12, 0, 9, 8, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11635482431142144,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15191852031534336,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨37612,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 1 (86659412462348393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (86659412462348393) splitn arean0 arean1
end FifthStrict.CloudFourTree37612
