import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0658
def c21032 : Cut := ⟨21032,[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11330424717364456,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21032 : AnnotatedLeaf := [⟨⟨611110006684531,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11892977056981866,[2, 1, 7, 4, 0, 9]⟩,.terminal⟩,⟨⟨4651198583945303,[9, 5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨42398657130978579,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12503651259337655,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21032 : CornerProof.Search := .done
def c21084 : Cut := ⟨21084,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10742864933851370,-8610882487532389),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f21084 : AnnotatedLeaf := [⟨⟨12514143133259954,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10094345578703701,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨4961578455697957,[0, 2, 10, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31087539597418240,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13399987272848081,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t21084 : CornerProof.Search := .done
def c21085 : Cut := ⟨21085,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f21085 : AnnotatedLeaf := [⟨⟨12514143133259954,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10094345578703701,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨4961578455697957,[0, 2, 10, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31087539597418240,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13399987272848081,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t21085 : CornerProof.Search := .done
def c21137 : Cut := ⟨21137,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16658142859399078,16998104958570488),(-5919981710178518,-5650891632443131),(4079545190056917,5439393586742556),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21137 : AnnotatedLeaf := [⟨⟨8515715798397999,[0, 8, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1534327752634824,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42153754007219396,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4624103698983840,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15229692780691875,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21137 : CornerProof.Search := .done
def c21207 : Cut := ⟨21207,[(63668139768255964,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-13598483966856393),(-14914586018057620,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f21207 : AnnotatedLeaf := [⟨⟨11980034880370669,[4, 0, 9, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5958090449649385,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16657707424365507,[4, 7, 8, 5, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28686330235992793,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8775431047549579,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t21207 : CornerProof.Search := .done
def c21216 : Cut := ⟨21216,[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21216 : AnnotatedLeaf := [⟨⟨10022836775301966,[0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17836034419017495,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15976524001552476,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16947481634469482,[8, 5, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨11274717207586515,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t21216 : CornerProof.Search := .done
def c21223 : Cut := ⟨21223,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-1359848396685640),(2152720621883097,6458161865649291)]⟩
def f21223 : AnnotatedLeaf := [⟨⟨25026157660165870,[7, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨9113441610795417,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5553706180716183,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16371174276412591,[7, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15993114309837872,[7, 0, 2, 3, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t21223 : CornerProof.Search := .done
def c21226 : Cut := ⟨21226,[(0,2358079250676146),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10494513031680097),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21226 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21226 : CornerProof.Search := .done
def c21227 : Cut := ⟨21227,[(0,2358079250676146),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10494513031680097),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21227 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21227 : CornerProof.Search := .done
def c21230 : Cut := ⟨21230,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-13110954895674728,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,-486273467605552),(4305441243766194,5721560316355977)]⟩
def f21230 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21230 : CornerProof.Search := .done
def c21231 : Cut := ⟨21231,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10225422953944710,10736916579463539),(-14959765408943461,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4290600261698143)]⟩
def f21231 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21231 : CornerProof.Search := .done
def c21232 : Cut := ⟨21232,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21232 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21232 : CornerProof.Search := .done
def c21318 : Cut := ⟨21318,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,679924198342819),(0,2152720621883097)]⟩
def f21318 : AnnotatedLeaf := [⟨⟨20782201384978547,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14316645833720212,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11569481982538368,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20034922125227910,[8, 10, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5354342711462897,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21318 : CornerProof.Search := .done
def c21337 : Cut := ⟨21337,[(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8586637268866447),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21337 : AnnotatedLeaf := [⟨⟨11350632909324422,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23938836549506182,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1430922008248182,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23101068011681062,[0, 9, 8, 5, 10, 1, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12236134559168086,[0, 9, 8, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t21337 : CornerProof.Search := .done
def c21347 : Cut := ⟨21347,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]⟩
def f21347 : AnnotatedLeaf := [⟨⟨1546938840385167,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨12851994229311634,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36121458581204454,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8656930740230207,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12880271646796472,[0, 2, 5, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 7 true (.side 5 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21347 : CornerProof.Search := .done
def c21348 : Cut := ⟨21348,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,679924198342819),(-4305441243766195,0)]⟩
def f21348 : AnnotatedLeaf := [⟨⟨3720460117033810,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24919167459174808,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9123743991482581,[0, 9, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19495734696145814,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14798487774090920,[0, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t21348 : CornerProof.Search := .done
def c21349 : Cut := ⟨21349,[(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21349 : AnnotatedLeaf := [⟨⟨22654202337851693,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2182401288982507,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31072879984314382,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8326982196321603,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7821128230457748,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t21349 : CornerProof.Search := .done
def c21372 : Cut := ⟨21372,[(63078619955586927,63668139768255964),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8159090380113834,9518938776799473),(-9130389638084174,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f21372 : AnnotatedLeaf := [⟨⟨2592340976689545,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14469361095644494,[0, 9, 7, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16711359347158327,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9930644415992396,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28353888202443170,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21372 : CornerProof.Search := .done
def cuts : List Cut := [c21032,c21084,c21085,c21137,c21207,c21216,c21223,c21226,c21227,c21230,c21231,c21232,c21318,c21337,c21347,c21348,c21349,c21372]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21032,t21032,c21032.box),(f21084,t21084,c21084.box),(f21085,t21085,c21085.box),(f21137,t21137,c21137.box),(f21207,t21207,c21207.box),(f21216,t21216,c21216.box),(f21223,t21223,c21223.box),(f21226,t21226,c21226.box),(f21227,t21227,c21227.box),(f21230,t21230,c21230.box),(f21231,t21231,c21231.box),(f21232,t21232,c21232.box),(f21318,t21318,c21318.box),(f21337,t21337,c21337.box),(f21347,t21347,c21347.box),(f21348,t21348,c21348.box),(f21349,t21349,c21349.box),(f21372,t21372,c21372.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21032 : FifthStrict.CornerKernel.rawCheck f21032 t21032 c21032.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21032 : StrictCut c21032 := physical c21032 f21032 t21032 check21032
theorem check21084 : FifthStrict.CornerKernel.rawCheck f21084 t21084 c21084.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21084 : StrictCut c21084 := physical c21084 f21084 t21084 check21084
theorem check21085 : FifthStrict.CornerKernel.rawCheck f21085 t21085 c21085.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21085 : StrictCut c21085 := physical c21085 f21085 t21085 check21085
theorem check21137 : FifthStrict.CornerKernel.rawCheck f21137 t21137 c21137.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21137 : StrictCut c21137 := physical c21137 f21137 t21137 check21137
theorem check21207 : FifthStrict.CornerKernel.rawCheck f21207 t21207 c21207.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21207 : StrictCut c21207 := physical c21207 f21207 t21207 check21207
theorem check21216 : FifthStrict.CornerKernel.rawCheck f21216 t21216 c21216.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21216 : StrictCut c21216 := physical c21216 f21216 t21216 check21216
theorem check21223 : FifthStrict.CornerKernel.rawCheck f21223 t21223 c21223.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21223 : StrictCut c21223 := physical c21223 f21223 t21223 check21223
theorem check21226 : FifthStrict.CornerKernel.rawCheck f21226 t21226 c21226.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21226 : StrictCut c21226 := physical c21226 f21226 t21226 check21226
theorem check21227 : FifthStrict.CornerKernel.rawCheck f21227 t21227 c21227.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21227 : StrictCut c21227 := physical c21227 f21227 t21227 check21227
theorem check21230 : FifthStrict.CornerKernel.rawCheck f21230 t21230 c21230.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21230 : StrictCut c21230 := physical c21230 f21230 t21230 check21230
theorem check21231 : FifthStrict.CornerKernel.rawCheck f21231 t21231 c21231.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21231 : StrictCut c21231 := physical c21231 f21231 t21231 check21231
theorem check21232 : FifthStrict.CornerKernel.rawCheck f21232 t21232 c21232.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21232 : StrictCut c21232 := physical c21232 f21232 t21232 check21232
theorem check21318 : FifthStrict.CornerKernel.rawCheck f21318 t21318 c21318.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21318 : StrictCut c21318 := physical c21318 f21318 t21318 check21318
theorem check21337 : FifthStrict.CornerKernel.rawCheck f21337 t21337 c21337.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21337 : StrictCut c21337 := physical c21337 f21337 t21337 check21337
theorem check21347 : FifthStrict.CornerKernel.rawCheck f21347 t21347 c21347.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21347 : StrictCut c21347 := physical c21347 f21347 t21347 check21347
theorem check21348 : FifthStrict.CornerKernel.rawCheck f21348 t21348 c21348.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21348 : StrictCut c21348 := physical c21348 f21348 t21348 check21348
theorem check21349 : FifthStrict.CornerKernel.rawCheck f21349 t21349 c21349.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21349 : StrictCut c21349 := physical c21349 f21349 t21349 check21349
theorem check21372 : FifthStrict.CornerKernel.rawCheck f21372 t21372 c21372.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21372 : StrictCut c21372 := physical c21372 f21372 t21372 check21372
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21032
  · exact area21084
  · exact area21085
  · exact area21137
  · exact area21207
  · exact area21216
  · exact area21223
  · exact area21226
  · exact area21227
  · exact area21230
  · exact area21231
  · exact area21232
  · exact area21318
  · exact area21337
  · exact area21347
  · exact area21348
  · exact area21349
  · exact area21372
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0658
