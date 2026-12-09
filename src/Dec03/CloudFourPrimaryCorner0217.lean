import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0217
def c1509 : Cut := ⟨1509,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-8956487281784920,-8610882487532389),(-6119317785085377,-5439393586742557),(-10597570162961114,-9722801059403833),(-2719696793371279,-1359848396685640),(-2152720621883098,-1709716298345439)]⟩
def f1509 : AnnotatedLeaf := [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t1509 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)) .done))
def c2010 : Cut := ⟨2010,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8610882487532389,-8072702332061615),(-12238635570170754,-11898673470999344),(-9956332876209325,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2010 : AnnotatedLeaf := [⟨⟨18434647507923200,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15096883628625152,[7, 1, 11, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14681682820513280,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13042828736588288,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10801551344278016,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t2010 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))) .done))
def c2175 : Cut := ⟨2175,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,339962099171409),(-2152720621883098,-1614540466412324)]⟩
def f2175 : AnnotatedLeaf := [⟨⟨11189785830516480,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26122661159428096,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5049965836035840,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16635339227168512,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13059841984779008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2175 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (2,0) (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)) .done)
def c2187 : Cut := ⟨2187,[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-12916323731298583,-10763603109415486),(0,339962099171409),(-4305441243766195,-2152720621883098)]⟩
def f2187 : AnnotatedLeaf := [⟨⟨46737613713918464,[10, 1, 11, 8, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3725724470090496,[12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13298768881673728,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3397441105635072,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4898045866610176,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 2 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)) .terminal)⟩]
def t2187 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) (.branch (2,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done)))
def c6748 : Cut := ⟨6748,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8340642730884127,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6748 : AnnotatedLeaf := [⟨⟨36666321312705024,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18162824594320640,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨9732369121934848,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨5896329537345792,[6, 2, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨1599749471621632,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t6748 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))))
def c259 : Cut := ⟨259,[(66026219018932111,66615738831601147),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-13185413809033971,-12916323731298583),(-18357953355256130,-17678029156913310),(-16145404664123229,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f259 : AnnotatedLeaf := [⟨⟨22770035413204224,[4, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨14908082982695936,[5, 2, 6, 1, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8787442169918208,[6, 1, 11, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6706600237359360,[7, 0, 4, 9, 5, 2, 6, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15437651483627520,[4, 5, 2, 10, 1, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3447781751122688,[5, 6, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t259 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))))
def c748 : Cut := ⟨748,[(66026219018932111,70742377520284405),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f748 : AnnotatedLeaf := [⟨⟨18813599576823040,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25692059560924160,[10, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5514288310972928,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18462722998645504,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1353058639469056,[6, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2221864951093248,[10, 1, 6, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t748 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done))))
def c940 : Cut := ⟨940,[(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,5526748243772218),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f940 : AnnotatedLeaf := [⟨⟨16412197846730752,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17231202942969856,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10135267546809856,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5947433646835200,[5, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9272833468077824,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13058658586504448,[4, 0, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t940 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)) .done)
def cuts : List Cut := [c1509,c2010,c2175,c2187,c6748,c259,c748,c940]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1509,t1509,c1509.box),(f2010,t2010,c2010.box),(f2175,t2175,c2175.box),(f2187,t2187,c2187.box),(f6748,t6748,c6748.box),(f259,t259,c259.box),(f748,t748,c748.box),(f940,t940,c940.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1509 : FifthStrict.CornerKernel.rawCheck f1509 t1509 c1509.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1509 : StrictCut c1509 := physical c1509 f1509 t1509 check1509
theorem check2010 : FifthStrict.CornerKernel.rawCheck f2010 t2010 c2010.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2010 : StrictCut c2010 := physical c2010 f2010 t2010 check2010
theorem check2175 : FifthStrict.CornerKernel.rawCheck f2175 t2175 c2175.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2175 : StrictCut c2175 := physical c2175 f2175 t2175 check2175
theorem check2187 : FifthStrict.CornerKernel.rawCheck f2187 t2187 c2187.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2187 : StrictCut c2187 := physical c2187 f2187 t2187 check2187
theorem check6748 : FifthStrict.CornerKernel.rawCheck f6748 t6748 c6748.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6748 : StrictCut c6748 := physical c6748 f6748 t6748 check6748
theorem check259 : FifthStrict.CornerKernel.rawCheck f259 t259 c259.box = true := check_of_batch batchCheckOK 5 rfl
theorem area259 : StrictCut c259 := physical c259 f259 t259 check259
theorem check748 : FifthStrict.CornerKernel.rawCheck f748 t748 c748.box = true := check_of_batch batchCheckOK 6 rfl
theorem area748 : StrictCut c748 := physical c748 f748 t748 check748
theorem check940 : FifthStrict.CornerKernel.rawCheck f940 t940 c940.box = true := check_of_batch batchCheckOK 7 rfl
theorem area940 : StrictCut c940 := physical c940 f940 t940 check940
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1509
  · exact area2010
  · exact area2175
  · exact area2187
  · exact area6748
  · exact area259
  · exact area748
  · exact area940
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0217
