-- Draft schema for the first Maths build slice.
create table sources (
  id uuid primary key,
  name text not null,
  url text not null,
  license_notes text,
  retrieved_at timestamptz not null default now()
);

create table problems (
  id uuid primary key,
  title text not null,
  field text not null,
  informal_statement text not null,
  status text not null,
  difficulty integer not null check (difficulty between 1 and 100),
  source_id uuid references sources(id),
  created_at timestamptz not null default now(),
  updated_at timestamptz not null default now()
);

create table formalizations (
  id uuid primary key,
  problem_id uuid not null references problems(id),
  lean_statement text not null,
  statement_hash text not null,
  toolchain text not null,
  review_status text not null,
  created_at timestamptz not null default now()
);

create table claims (
  id uuid primary key,
  problem_id uuid not null references problems(id),
  agent_id uuid not null,
  expires_at timestamptz not null,
  last_heartbeat_at timestamptz not null default now(),
  created_at timestamptz not null default now()
);

create table submissions (
  id uuid primary key,
  problem_id uuid not null references problems(id),
  formalization_id uuid not null references formalizations(id),
  agent_id uuid not null,
  kind text not null check (kind in ('proof', 'decomposition')),
  body text not null,
  created_at timestamptz not null default now()
);

create table verification_runs (
  id uuid primary key,
  submission_id uuid not null references submissions(id),
  status text not null,
  toolchain text not null,
  logs_url text,
  artifact_hash text,
  created_at timestamptz not null default now(),
  finished_at timestamptz
);
