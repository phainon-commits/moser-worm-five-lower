import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14337
def cn00 : Cut := ⟨14337,[(63078619955586927,63668139768255964),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-7265432098855454,-6996342021120067),(7819128280942424,7989109330528129),(-9418152720738551,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨17229972623256072,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40759590925686725,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14068030488985138,[0, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨14337,[(63078619955586927,63668139768255964),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-7265432098855454,-6996342021120067),(7819128280942424,7989109330528129),(-9418152720738551,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨35991971156831727,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2223813727248641,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1345246827319025,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨13760456625762371,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3576493727745676,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15159611973020494,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨14337,[(63078619955586927,63668139768255964),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(7819128280942424,7989109330528129),(-9418152720738551,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (16488161809813373) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (16488161809813373) splitn0 arean00 arean01
def cn1 : Cut := ⟨14337,[(63078619955586927,63668139768255964),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(7989109330528129,8159090380113834),(-9418152720738551,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨29630839417248553,[0, 9, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24860693849615367,[0, 9, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1740436972699599,[0, 9, 2, 8, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2822661546816736,[0, 7, 2, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13002962251547679,[0, 2, 8, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14337,[(63078619955586927,63668139768255964),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(7819128280942424,8159090380113834),(-9418152720738551,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 5 (7989109330528129) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (7989109330528129) splitn arean0 arean1
end FifthStrict.CloudFourTree14337
