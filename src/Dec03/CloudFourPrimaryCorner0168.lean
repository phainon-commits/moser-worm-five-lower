import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0168
def c906 : Cut := ⟨906,[(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-679924198342820,0),(-3498171010560034,-3363625971692341),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1529829446271345,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f906 : AnnotatedLeaf := [⟨⟨23180798419276032,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨9870548633964032,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5674494784549120,[12, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13479846959491072,[4, 12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11438863353228800,[12, 0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8413041887418880,[12, 0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t906 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))))
def c942 : Cut := ⟨942,[(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5526748243772218),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-6799241983428197,-6119317785085377),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f942 : AnnotatedLeaf := [⟨⟨5556659964271104,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2071956657757696,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10733668854952448,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25636943982774272,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4886867028269312,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23171497549903104,[5, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t942 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)
def c973 : Cut := ⟨973,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-3059658892542689,-2889677842956984),(0,538180155470774)]⟩
def f973 : AnnotatedLeaf := [⟨⟨8905093828844544,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20310599036072448,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨14681488153773056,[12, 0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18952573211864832,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4200527733489664,[12, 0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5007312073883392,[12, 0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t973 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,0) .done (.branch (0,1) .done .done)) .done) .done)
def c982 : Cut := ⟨982,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3059658892542689,-2719696793371279),(538180155470774,807270233206161)]⟩
def f982 : AnnotatedLeaf := [⟨⟨5789993723185920,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨20634325347347712,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14771115239650048,[12, 0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨16537917635248128,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨4874823705844480,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨9449418386651648,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t982 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done .done)) .done) .done)
def c1206 : Cut := ⟨1206,[(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(8839014578456653,9518938776799473),(-6054526749046212,-5919981710178518),(2719696793371278,4079545190056917),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1206 : AnnotatedLeaf := [⟨⟨9125923730040320,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19763124175460608,[0, 2, 10, 1, 4, 5]⟩,.terminal⟩,⟨⟨17561881391810048,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6258248133712128,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1071927050076928,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨18276489556827904,[1, 5, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t1206 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))
def c1231 : Cut := ⟨1231,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-4574531321501583,-4439986282633889),(339962099171409,509943148757114),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1231 : AnnotatedLeaf := [⟨⟨33124934232937984,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16163710276410624,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8155249052790016,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7633417832539392,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6304541988423424,[3, 4, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨675740654826496,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t1231 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)
def c1386 : Cut := ⟨1386,[(66026219018932111,68384298269608258),(339563412097365133,340005551956866910),(5305678314021330,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f1386 : AnnotatedLeaf := [⟨⟨47632795263161344,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9887645883514880,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4204968332826112,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4000116041638912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3338146465539072,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2993922051247616,[4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t1386 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))
def c1440 : Cut := ⟨1440,[(69563337894946331,70742377520284405),(343542670832881130,343984810692382908),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7803612254326228,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f1440 : AnnotatedLeaf := [⟨⟨1975601299556864,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27685071316291328,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6037080054155008,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12062542571299584,[6, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1911056385463552,[12, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22386242411161600,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t1440 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (0,0) .done .done))))
def cuts : List Cut := [c906,c942,c973,c982,c1206,c1231,c1386,c1440]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f906,t906,c906.box),(f942,t942,c942.box),(f973,t973,c973.box),(f982,t982,c982.box),(f1206,t1206,c1206.box),(f1231,t1231,c1231.box),(f1386,t1386,c1386.box),(f1440,t1440,c1440.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check906 : FifthStrict.CornerKernel.rawCheck f906 t906 c906.box = true := check_of_batch batchCheckOK 0 rfl
theorem area906 : StrictCut c906 := physical c906 f906 t906 check906
theorem check942 : FifthStrict.CornerKernel.rawCheck f942 t942 c942.box = true := check_of_batch batchCheckOK 1 rfl
theorem area942 : StrictCut c942 := physical c942 f942 t942 check942
theorem check973 : FifthStrict.CornerKernel.rawCheck f973 t973 c973.box = true := check_of_batch batchCheckOK 2 rfl
theorem area973 : StrictCut c973 := physical c973 f973 t973 check973
theorem check982 : FifthStrict.CornerKernel.rawCheck f982 t982 c982.box = true := check_of_batch batchCheckOK 3 rfl
theorem area982 : StrictCut c982 := physical c982 f982 t982 check982
theorem check1206 : FifthStrict.CornerKernel.rawCheck f1206 t1206 c1206.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1206 : StrictCut c1206 := physical c1206 f1206 t1206 check1206
theorem check1231 : FifthStrict.CornerKernel.rawCheck f1231 t1231 c1231.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1231 : StrictCut c1231 := physical c1231 f1231 t1231 check1231
theorem check1386 : FifthStrict.CornerKernel.rawCheck f1386 t1386 c1386.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1386 : StrictCut c1386 := physical c1386 f1386 t1386 check1386
theorem check1440 : FifthStrict.CornerKernel.rawCheck f1440 t1440 c1440.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1440 : StrictCut c1440 := physical c1440 f1440 t1440 check1440
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area906
  · exact area942
  · exact area973
  · exact area982
  · exact area1206
  · exact area1231
  · exact area1386
  · exact area1440
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0168
